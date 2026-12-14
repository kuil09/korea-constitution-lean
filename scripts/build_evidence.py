#!/usr/bin/env python3
"""Build a versioned, source-linked Constitution evidence catalog without a network.

The reference resolver is a Python data check, not a Lean theorem. The Lean build
report is carried separately and never upgrades the resolver into a formal proof.
Consumers may call build_catalog(stats) or write_catalog(stats, site_directory).
With no --stats the CLI produces an explicitly unverified local preview.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path
from typing import Any

import gen_text
from build_identity import SCHEMA as SOURCE_FINGERPRINT_SCHEMA, source_fingerprint

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "kuil09/korea-constitution-lean"
OFFICIAL_URL = "https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=61603&efYd=19880225"
VERSION_ID = "kr-constitution-1987-10-29"
SCHEMA_VERSION = "1.0"
CLASS_CODES = {"provable": "A", "structureOnly": "B", "predicateOnly": "C"}
CLASSIFICATIONS = {
    "A": {"code": "A", "label": "규칙 모델", "description": "수·기간·조건 등의 규칙을 모델로 적고 귀결을 증명합니다. 조 전체의 법적 해석이 확정되었다는 뜻은 아닙니다."},
    "B": {"code": "B", "label": "구조 모델", "description": "기관·권한·위임의 구조를 데이터와 대조 정리로 표현합니다."},
    "C": {"code": "C", "label": "열린 해석", "description": "필요성·존엄·공공복리 등 개방적 규범은 외부 해석 가정으로 남깁니다."},
}
CHAPTER_FILES = {
    1: "Ch01General", 2: "Ch02Rights", 3: "Ch03Assembly", 4: "Ch04Executive",
    5: "Ch05Courts", 6: "Ch06ConstitutionalCourt", 7: "Ch07Elections",
    8: "Ch08LocalAutonomy", 9: "Ch09Economy", 10: "Ch10Amendment",
}
LIMITATIONS = [
    "1988-02-25 시행본 한 판본을 수록합니다. 사건 발생일의 적용 법령과 경과규정 판단은 별도 작업입니다.",
    "Lean 검증은 명시된 정의와 가정에 대한 검증입니다. 모델이 법문의 올바른 해석인지, 실제 사건이 위헌인지 판정하지 않습니다.",
    "참조 추출은 숫자로 적힌 조·항·호 및 일부 상대 참조를 찾는 Python 검사입니다. 자연어 참조 전체의 추출 완전성을 증명하지 않습니다.",
    "법률·대통령령·규칙·국제법의 위임 자리는 표시하지만 해당 법령의 현행 내용과 개정 이력은 아직 연결하지 않았습니다.",
    "판례·학설·사실 인정·현행 하위 법령의 특별 규정은 이 데이터의 검증 범위에 포함되지 않습니다.",
    "검토 메모와 라벨은 저장소 스냅샷입니다. 현재 GitHub 이슈·토론의 개폐 상태를 뜻하지 않습니다.",
    "정리 연결은 선언 이름의 조 번호 접두어를 사용하는 부분 색인입니다. 조문과 정리의 의미적 대응 전체를 증명하지 않습니다.",
    "주제별 읽기 경로는 편집자의 안내이며 조문에 명시된 인용 관계가 아닙니다.",
]

# A complete explicit article reference is one token, so its paragraph/item must
# not be incorrectly counted again as a same-article reference.
TOKEN_RE = re.compile(
    r"(?P<article>(?:(?P<part>부칙)\s*)?제\s*(?P<artn>\d+)\s*조"
    r"(?P<branch>의\s*\d+)?(?:\s*제\s*(?P<artp>\d+)\s*항)?"
    r"(?:\s*제\s*(?P<arti>\d+)\s*호)?)"
    r"|(?P<paragraph>제\s*(?P<pn>\d+)\s*항(?:\s*제\s*(?P<pi>\d+)\s*호)?)"
    r"|(?P<item>제\s*(?P<in>\d+)\s*호)"
    r"|(?P<relative>전항|전조|전호|동항|동조|동호)"
)
LIST_BRIDGE = re.compile(r"\s*(?:(?:및|과|와|또는|,|ㆍ|·|부터|내지|~|∼|–|-)\s*)+")
RANGE_BRIDGE = re.compile(r"\s*(?:부터|내지|~|∼|–|-)\s*")
LAW_PREFIX = re.compile(r"(?:「(?P<quoted>[^」]+)」|(?P<plain>[가-힣A-Za-z]+(?:법|령|규칙)))\s*$")
DECL_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(]+)")


def article_id(part: str, number: int) -> str:
    return f"{part}-{number}"


def address(part: str, number: int, paragraph: int | None = None, item: int | None = None) -> dict:
    return {"part": part, "article": number, "paragraph": paragraph, "item": item}


def target_status(target: dict | None, article_index: dict[tuple[str, int], dict]) -> str:
    """Do not coerce an unnumbered paragraph (0) to an explicit paragraph 1."""
    if target is None:
        return "unresolved"
    article = article_index.get((target["part"], target["article"]))
    if article is None:
        return "missing_in_snapshot"
    if target["paragraph"] is None:
        return "present" if target["item"] is None else "unresolved"
    para = next((p for p in article["paras"] if p["num"] == target["paragraph"]), None)
    if para is None:
        return "missing_in_snapshot"
    if target["item"] in (None, 0):
        return "present"
    return "present" if any(n == target["item"] for n, _ in para["items"]) else "missing_in_snapshot"


def _decode_token(match: re.Match, source: dict, text: str, previous: dict | None) -> dict:
    target = None
    external = None
    reason = "동일 판본의 조·항·호 존재 여부를 확인합니다."
    kind = "relative"
    level = None
    inherited = False
    bridge = text[previous["end"]:match.start()] if previous else ""
    connected = previous is not None and bool(LIST_BRIDGE.fullmatch(bridge))
    compound_relative = previous is not None and not bridge.strip() and previous.get("relative") in ("동조", "동항")
    if match["article"]:
        kind, level = "explicit_article", "article"
        prefix = LAW_PREFIX.search(text[max(0, match.start() - 100):match.start()])
        law = (prefix["quoted"] or prefix["plain"]) if prefix else None
        external = law if law not in (None, "헌법", "대한민국헌법") else None
        if not law and connected:
            external = previous["externalLaw"]
        part = "addenda" if match["part"] else ("main" if law in ("헌법", "대한민국헌법") else source["part"])
        paragraph = int(match["artp"]) if match["artp"] is not None else None
        item = int(match["arti"]) if match["arti"] is not None else None
        if item is not None and paragraph is None:
            paragraph = 0  # 제89조제16호: numbered items of an unnumbered paragraph.
        target = address(part, int(match["artn"]), paragraph, item)
        if paragraph is not None:
            level = "item" if item is not None else "paragraph"
        if match["branch"]:
            target = None
            reason = "가지번호 조문 표기는 이 헌법 판본의 참조 해석기에서 지원하지 않습니다."
    elif match["paragraph"]:
        kind, level = "same_article_paragraph", "paragraph"
        base = source
        relative_article = compound_relative and previous["relative"] == "동조"
        if relative_article:
            # "동조 제2항" retains the resolved article; without an antecedent
            # the entire compound stays unresolved instead of falling back to
            # the article containing this text.
            base = previous["target"]
            external = previous["externalLaw"]
            kind, inherited = "relative", True
            reason = "직전 동조의 조 범위를 항·호 참조에 유지했습니다." if base else "동조의 선행 조문을 확정하지 못하여 항·호 참조도 미확정으로 남깁니다."
        elif connected and previous["target"] and previous["kind"] != "same_article_paragraph":
            base = previous["target"]
            external = previous["externalLaw"]
            kind, inherited = "explicit_article", True
        target = address(base["part"], base["article"], int(match["pn"]), int(match["pi"]) if match["pi"] else None) if base else None
        if match["pi"]:
            level = "item"
        if previous and not connected and not inherited and (previous["externalLaw"] or previous["kind"] == "explicit_article") and not re.search(r"[.!?。]", bridge):
            # A phrase such as "민법 제1조에 따라 제2항" need not refer to this
            # article's paragraph 2. Do not silently turn an ambiguous scope
            # into a successful reference check.
            target = None
            reason = "직전의 다른 조·법령 참조와 연결된 항의 범위를 확정하지 못했습니다."
    elif match["item"]:
        kind, level = "same_article_item", "item"
        relative_paragraph = compound_relative and previous["relative"] == "동항"
        if relative_paragraph:
            base = previous["target"]
            external = previous["externalLaw"]
            kind, inherited = "relative", True
            reason = "직전 동항의 조·항 범위를 호 참조에 유지했습니다." if base else "동항의 선행 항을 확정하지 못하여 호 참조도 미확정으로 남깁니다."
        else:
            base = previous["target"] if connected and previous["target"] else source
            external = previous["externalLaw"] if connected else None
        target = address(base["part"], base["article"], base["paragraph"] or 0, int(match["in"])) if base else None
    else:
        relative = match["relative"]
        level = {"조": "article", "항": "paragraph", "호": "item"}[relative[-1]]
        if relative.startswith("동"):
            if previous and previous["target"]:
                prior = previous["target"]
                external = previous["externalLaw"]
                if level == "article":
                    target = address(prior["part"], prior["article"])
                elif level == "paragraph" and prior["paragraph"] is not None:
                    target = address(prior["part"], prior["article"], prior["paragraph"])
                elif level == "item" and prior["item"] is not None:
                    target = dict(prior)
            reason = "같은 항/호 문자열 안의 직전 명시 참조를 선행사로 사용했습니다." if target else "같은 항/호 문자열 안에서 상대 참조의 선행사를 확정하지 못했습니다."
        elif level == "article" and source["article"] > 1:
            target = address(source["part"], source["article"] - 1)
        elif level == "paragraph" and source["paragraph"] > 1:
            target = address(source["part"], source["article"], source["paragraph"] - 1)
        elif level == "item" and source["item"] > 1:
            target = address(source["part"], source["article"], source["paragraph"], source["item"] - 1)
        else:
            reason = "번호 없는 항 또는 첫 조·항·호에서는 이전 참조를 확정하지 않습니다."
    if external:
        reason = f"{external}의 조문은 헌법 원문 스냅샷 밖에 있습니다."
    return {
        "start": match.start(), "end": match.end(), "target": target,
        "externalLaw": external, "kind": kind, "level": level,
        "reason": reason, "inherited": inherited, "relative": match["relative"],
    }


def extract_references(text: str, source: dict, article_index: dict[tuple[str, int], dict]) -> list[dict]:
    """Resolve a deliberately bounded grammar; unresolved constructs stay visible.

    Offsets are into one paragraph/item's normalized text, in Unicode codepoints.
    Ranges expand to individual targets but retain the complete original quote.
    Unqualified references in addenda remain in addenda, unless 헌법 is explicit.
    """
    tokens = []
    previous = None
    for match in TOKEN_RE.finditer(text):
        token = _decode_token(match, source, text, previous)
        tokens.append(token)
        previous = token
    rows = []
    index = 0
    while index < len(tokens):
        token = tokens[index]
        targets = [token["target"]]
        end = token["end"]
        kind = token["kind"]
        reason = token["reason"]
        if index + 1 < len(tokens):
            following = tokens[index + 1]
            bridge = text[token["end"]:following["start"]]
            if RANGE_BRIDGE.fullmatch(bridge):
                end = following["end"]
                if text[end:].startswith("까지"):
                    end += 2
                start_target, end_target = token["target"], following["target"]
                level = token["level"]
                same_scope = start_target is not None and end_target is not None and level == following["level"] and token["externalLaw"] == following["externalLaw"]
                if same_scope:
                    scope_fields = {"article": ("part",), "paragraph": ("part", "article"), "item": ("part", "article", "paragraph")}[level]
                    same_scope = all(start_target[k] == end_target[k] for k in scope_fields)
                if same_scope and 0 <= end_target[level] - start_target[level] <= 999:
                    targets = [dict(start_target, **{level: n}) for n in range(start_target[level], end_target[level] + 1)]
                    reason = "명시된 참조 범위를 개별 목표로 펼쳐 동일 판본에서 확인했습니다."
                else:
                    targets = [None]
                    reason = "서로 다른 범위·역순·과도한 범위의 참조를 확정하지 못했습니다."
                kind = "range"
                index += 1
        for target in targets:
            external = token["externalLaw"]
            status = "out_of_scope" if external else target_status(target, article_index)
            target_reason = reason
            if status == "missing_in_snapshot":
                target_reason = "이 판본 데이터에서 목표 조·항·호를 찾지 못했습니다. 법적 오류 여부는 판단하지 않습니다."
            rows.append({
                "kind": kind,
                "fromArticle": article_id(source["part"], source["article"]),
                "toArticle": article_id(target["part"], target["article"]) if target is not None and not external else None,
                "from": dict(source), "to": target if not external else None,
                "quote": text[token["start"]:end],
                "sourceSpan": {"start": token["start"], "end": end, "unit": "unicode_codepoints", "container": "item" if source["item"] else "paragraph"},
                "status": status, "method": "python_reference_resolution",
                "claimKind": "reference_target_presence", "reason": target_reason,
                "externalLaw": external,
            })
        index += 1
    for row_index, row in enumerate(rows):
        row["id"] = f"ref-{article_id(source['part'], source['article'])}-p{source['paragraph']}-i{source['item']}-{row['sourceSpan']['start']}-{row_index}"
    return rows


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _commit(stats: dict) -> str | None:
    value = stats.get("commit")
    return value if isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) else None


def _repository(stats: dict) -> str:
    value = stats.get("repository", REPOSITORY)
    return value if isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", value) else REPOSITORY


def _blob_url(stats: dict, path: str, line: int | None = None) -> str | None:
    commit = _commit(stats)
    # build_catalog computes this once, before reading source records. A bare
    # commit from an old report cannot identify current text or line numbers.
    current_digest = stats.get("_currentSourceTreeSha256")
    if commit is None or not isinstance(current_digest, str) or not re.fullmatch(r"[0-9a-f]{64}", current_digest):
        return None
    if stats.get("sourceTreeSha256") != current_digest or stats.get("sourceFingerprintSchema") != SOURCE_FINGERPRINT_SCHEMA:
        return None
    return f"https://github.com/{_repository(stats)}/blob/{commit}/{path}" + (f"#L{line}" if line else "")


def _build_report(stats: dict, *, current_digest: str | None = None) -> dict:
    ci = stats.get("ci") or {}
    audit = stats.get("audit") or {}
    constants = audit.get("constants")
    audit_ok = audit.get("ok") is True and isinstance(constants, int) and not isinstance(constants, bool) and constants > 0
    current_digest = current_digest or source_fingerprint(ROOT)
    digest = stats.get("sourceTreeSha256")
    digest = digest if isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest) else None
    identity_matches = digest == current_digest and stats.get("sourceFingerprintSchema") == SOURCE_FINGERPRINT_SCHEMA
    verified = _commit(stats) is not None and ci.get("build") == "success" and ci.get("axiomAudit") == "ok" and audit_ok and identity_matches
    return {
        "commit": _commit(stats), "repository": _repository(stats),
        "builtAt": stats.get("builtAt") or None, "runUrl": stats.get("runUrl") or None,
        "leanVersion": stats.get("leanVersion") or (ROOT / "lean-toolchain").read_text().strip(),
        "verification": "verified" if verified else "not_verified",
        "scope": "Lean 문언 모델의 빌드와 허용 공리 감사. 참조 추출의 완전성·법적 해석·현실 사실은 포함하지 않습니다.",
        "evidenceBasis": "supplied_build_report" if stats else "no_build_report",
        "ciBuild": ci.get("build") or "unknown", "axiomAudit": ci.get("axiomAudit") or "unknown",
        "auditConstants": constants if isinstance(constants, int) and not isinstance(constants, bool) else None,
        "auditOk": bool(audit_ok),
        "sourceTreeSha256": digest, "currentSourceTreeSha256": current_digest,
        "sourceFingerprintSchema": SOURCE_FINGERPRINT_SCHEMA,
        "sourceFingerprintMatches": identity_matches,
    }


def _source_lines() -> dict[tuple[str, int], int]:
    part = "main"
    rows = {}
    for number, line in enumerate(gen_text.SRC.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("부칙"):
            part = "addenda"
        match = re.match(r"^제(\d+)조(?:\s|$)", line)
        if match:
            rows[(part, int(match[1]))] = number
    return rows


def _lean_code(text: str) -> str:
    """Blank nested comments and strings without moving source line numbers."""
    out = list(text)
    depth = 0
    quoted = False
    index = 0
    while index < len(text):
        pair = text[index:index + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out[index:index + 2] = "  "
                index += 2
                continue
            if pair == "-/":
                depth -= 1
                out[index:index + 2] = "  "
                index += 2
                continue
            if text[index] != "\n":
                out[index] = " "
        elif quoted:
            if text[index] == "\\" and index + 1 < len(text):
                out[index] = " "
                if text[index + 1] != "\n":
                    out[index + 1] = " "
                index += 2
                continue
            if text[index] == '"':
                quoted = False
            if text[index] != "\n":
                out[index] = " "
        elif pair == "/-":
            depth = 1
            out[index:index + 2] = "  "
            index += 2
            continue
        elif pair == "--":
            while index < len(text) and text[index] != "\n":
                out[index] = " "
                index += 1
            continue
        elif text[index] == '"':
            quoted = True
            out[index] = " "
        index += 1
    return "".join(out)


def _theorem_index(stats: dict) -> dict[str, list[dict]]:
    rows: dict[str, list[dict]] = {}
    for path in sorted((ROOT / "KoreaConstitution").rglob("*.lean")):
        relative = path.relative_to(ROOT).as_posix()
        for line_number, line in enumerate(_lean_code(path.read_text(encoding="utf-8")).splitlines(), 1):
            match = DECL_RE.match(line)
            if not match or match[1] != "theorem":
                continue
            name = match[2]
            article = re.match(r"(?:art|addendum)(\d+)(?:_|$)", name)
            if not article:
                continue
            part = "addenda" if name.startswith("addendum") else "main"
            key = article_id(part, int(article[1]))
            rows.setdefault(key, []).append({"name": name, "path": relative, "line": line_number, "url": _blob_url(stats, relative, line_number)})
    return rows


def _sections(body: str) -> dict[str, str]:
    pieces = re.split(r"(?m)^##\s+(.+)\n", body)
    return {pieces[i].strip(): pieces[i + 1].strip() for i in range(1, len(pieces) - 1, 2)}


def _review_article_ids(scope: str, articles: list[dict]) -> list[str]:
    known = {a["id"] for a in articles}
    part = "addenda" if scope.strip().startswith("부칙") else "main"
    found = []
    for match in re.finditer(r"(?:(부칙)\s*)?제(\d+)조(?:\s*(?:부터|내지|~|–|-)\s*제?(\d+)조(?:까지)?)?", scope):
        scoped_part = "addenda" if match[1] else part
        first = int(match[2]); last = int(match[3]) if match[3] else first
        if first <= last <= first + 999:
            found.extend(article_id(scoped_part, n) for n in range(first, last + 1))
    if not found:
        chapters = {int(n) for n in re.findall(r"제(\d+)장", scope)}
        found = [a["id"] for a in articles if a["chapter"] in chapters and a["part"] == "main"]
    if not found and scope.strip() == "부칙":
        found = [a["id"] for a in articles if a["part"] == "addenda"]
    return list(dict.fromkeys(key for key in found if key in known))


def _issue_tags(tag: dict) -> list[int]:
    """These are related issues, not a guessed issue ID for the backlog key."""
    path = ROOT / tag["file"]
    if not path.is_file():
        return []
    lines = path.read_text(encoding="utf-8").splitlines()
    numbers = []
    for index, line in enumerate(lines):
        if "worklist" in tag:
            matched = bool(re.match(r"\s*\(\s*" + str(tag["worklist"]) + r"\s*,", line))
        else:
            declaration = DECL_RE.match(line)
            matched = bool(declaration and declaration[2] == tag.get("decl"))
        if not matched:
            continue
        numbers.extend(int(n) for n in re.findall(r"REVIEW:\s*#(\d+)", line))
        # Multiple review tags can precede the same declaration; no attempt is
        # made to claim which one is this particular backlog key.
        for prior in reversed(lines[:index]):
            if not prior.strip():
                break
            if prior.lstrip().startswith("--"):
                numbers.extend(int(n) for n in re.findall(r"REVIEW:\s*#(\d+)", prior))
            else:
                break
    return sorted(set(numbers))


def _reviews(stats: dict, articles: list[dict]) -> list[dict]:
    rows = []
    for filename, field, kind in (("review_backlog.json", "issues", "review"), ("review_discussions.json", "discussions", "discussion")):
        relative = f"scripts/{filename}"
        payload = json.loads((ROOT / relative).read_text(encoding="utf-8"))
        for entry in payload[field]:
            sections = _sections(entry["body"])
            article_ids = _review_article_ids(sections.get("조문", ""), articles)
            if not article_ids and entry.get("issues"):
                related = set(entry["issues"])
                article_ids = list(dict.fromkeys(key for row in rows if row["key"] in related for key in row["articleIds"]))
            issue_numbers = sorted({n for tag in entry.get("tags", []) for n in _issue_tags(tag)})
            issue_urls = [f"https://github.com/{_repository(stats)}/issues/{n}" for n in issue_numbers]
            source_url = _blob_url(stats, relative)
            rows.append({
                "id": f"{kind}-{entry['key']}", "key": entry["key"], "kind": kind,
                "title": entry["title"], "articleIds": article_ids,
                "scope": sections.get("조문", ""),
                "question": sections.get("검토자 질문", entry["title"] if kind == "discussion" else ""),
                "assumptions": sections.get("현재 선택/가정", ""),
                "alternatives": sections.get("대안 해석", sections.get("후보", "")),
                "impact": sections.get("영향", sections.get("각 읽기에서 바뀌는 선언", "")),
                "sourcePath": relative, "sourceUrl": source_url,
                "url": issue_urls[0] if len(issue_urls) == 1 else source_url,
                "relatedIssueNumbers": issue_numbers, "relatedIssueUrls": issue_urls,
                "issueLinkBasis": "declaration_review_tags",
                "snapshotLabels": entry.get("labels", []), "liveState": None,
                "provenance": "repository_review_note",
                "note": "저장소의 검토 메모이며 공식 원문이 아닙니다. 라벨과 링크는 현재 이슈 상태의 확인 결과가 아닙니다.",
            })
    return rows


def _paragraph_text(para: dict) -> str:
    marker = chr(0x2460 + para["num"] - 1) if para["num"] else ""
    return marker + para["text"] + "".join(f"\n{n}. {text}" for n, text in para["items"])


def build_catalog(stats: dict | None = None) -> dict:
    stats = stats or {}
    source_before = source_fingerprint(ROOT)
    build_report = _build_report(stats, current_digest=source_before)
    link_stats = dict(stats, _currentSourceTreeSha256=source_before)
    enforcement, preamble, preamble_date, divisions, raw_articles, addenda_header = gen_text.parse()
    if not ("1988. 2. 25." in enforcement and "1987. 10. 29." in enforcement and "헌법 제10호" in enforcement):
        raise ValueError("Source version changed: update version metadata before building evidence")
    main_numbers = [a["num"] for a in raw_articles if a["part"] == "main"]
    addenda_numbers = [a["num"] for a in raw_articles if a["part"] == "addenda"]
    if main_numbers != list(range(1, 131)) or addenda_numbers != list(range(1, 7)):
        raise ValueError("The fixed Constitution snapshot must contain main 1..130 and addenda 1..6")
    raw_index = {(a["part"], a["num"]): a for a in raw_articles}
    chapter_names = {n: title for n, section, subsection, title in divisions if section == 0 and subsection == 0}
    class_map = gen_text.load_classes()
    lines = _source_lines()
    theorems = _theorem_index(link_stats)
    topics = json.loads((ROOT / "source" / "topics.json").read_text(encoding="utf-8"))
    articles, references, delegations, mentions = [], [], [], []
    for raw in raw_articles:
        key = article_id(raw["part"], raw["num"])
        label = ("부칙 " if raw["part"] == "addenda" else "") + f"제{raw['num']}조"
        code = CLASS_CODES[class_map[raw["num"]] if raw["part"] == "main" else gen_text.ADDENDA_CLASSES[raw["num"]]]
        unit = CHAPTER_FILES[raw["chapter"]] if raw["part"] == "main" else "Addenda"
        path = f"KoreaConstitution/Chapters/{unit}.lean"
        row = {
            "id": key, "canonicalId": f"urn:kr:constitution:1987-10-29:{raw['part']}:{raw['num']}",
            "part": raw["part"], "num": raw["num"], "label": label,
            "chapter": raw["chapter"], "chapterTitle": chapter_names.get(raw["chapter"], "부칙"),
            "section": raw["section"], "subsection": raw["subsection"],
            "text": label + "\n" + "\n".join(_paragraph_text(p) for p in raw["paras"]),
            "paragraphs": [{"num": p["num"], "text": p["text"], "items": [{"num": n, "text": txt} for n, txt in p["items"]]} for p in raw["paras"]],
            "classification": dict(CLASSIFICATIONS[code]),
            "sourceUrl": OFFICIAL_URL, "sourceLine": lines[(raw["part"], raw["num"])],
            "sourceFileUrl": _blob_url(link_stats, "source/constitution.txt", lines[(raw["part"], raw["num"])]),
            "formalization": {"path": path, "url": _blob_url(link_stats, path), "mappingMethod": "declaration_name_prefix", "theorems": theorems.get(key, [])},
            "reviewIds": [], "referenceIds": [], "delegationIds": [],
            "topicIds": [topic["id"] for topic in topics if key in topic["articleIds"]],
        }
        for para in raw["paras"]:
            for item, text in [(0, para["text"])] + list(para["items"]):
                origin = address(raw["part"], raw["num"], para["num"], item)
                found = extract_references(text, origin, raw_index)
                references.extend(found)
                row["referenceIds"].extend(ref["id"] for ref in found)
                delegees, statute_mentions, unclaimed = gen_text.classify(text)
                if unclaimed:
                    raise ValueError(f"Unclassified statute words in {key}: {unclaimed}")
                for entries, collection, prefix in ((delegees, delegations, "delegation"), (statute_mentions, mentions, "mention")):
                    for kind, quote, start in entries:
                        identifier = f"{prefix}-{key}-p{para['num']}-i{item}-{start}"
                        collection.append({
                            "id": identifier, "articleId": key, "from": dict(origin), "kind": kind,
                            "quote": quote, "sourceSpan": {"start": start, "end": start + len(quote), "unit": "unicode_codepoints", "container": "item" if item else "paragraph"},
                            "status": "external_scope_unmapped" if prefix == "delegation" else "statute_mention",
                            "method": "existing_text_generator_patterns",
                            "note": "헌법이 맡긴 사항의 실제 하위 법령 연결은 아직 수록하지 않았습니다." if prefix == "delegation" else "위임으로 분류하지 않은 법령 언급입니다.",
                        })
                        if prefix == "delegation":
                            row["delegationIds"].append(identifier)
        articles.append(row)
    reviews = _reviews(link_stats, articles)
    for row in articles:
        row["reviewIds"] = [review["id"] for review in reviews if row["id"] in review["articleIds"]]
    counts = Counter(ref["status"] for ref in references)
    source = {
        "id": VERSION_ID, "title": "대한민국헌법", "lawNumber": "헌법 제10호",
        "promulgatedOn": "1987-10-29", "effectiveFrom": "1988-02-25", "versionLabel": enforcement,
        "officialUrl": OFFICIAL_URL, "retrievedAt": None,
        "retrievalNote": "기존 원문 보관 파일에 수집 시각이 기록되어 있지 않습니다. 빌드 시각과 구분합니다.",
        "textPath": "source/constitution.txt", "textSha256": _sha256(gen_text.SRC),
        "archivePath": "source/lsInfoR_61603.html", "archiveSha256": _sha256(ROOT / "source" / "lsInfoR_61603.html"),
        "hashAlgorithm": "sha256", "snapshotOnly": True,
    }
    catalog = {
        "schemaVersion": SCHEMA_VERSION, "product": "대한민국헌법 근거 지도",
        "source": source, "build": build_report,
        "coverage": {
            "mainArticles": len(main_numbers), "addendaArticles": len(addenda_numbers),
            "paragraphs": sum(len(a["paras"]) for a in raw_articles),
            "items": sum(len(p["items"]) for a in raw_articles for p in a["paras"]),
            "references": len(references), "referenceStatuses": {k: counts[k] for k in ("present", "missing_in_snapshot", "unresolved", "out_of_scope")},
            "crossArticleReferences": sum(1 for r in references if r["toArticle"] is not None and r["fromArticle"] != r["toArticle"]),
            "delegationSites": len(delegations), "statuteMentions": len(mentions), "reviewNotes": len(reviews),
            "referenceCheckMethod": "python_reference_resolution", "referenceExtractionComplete": False,
            "externalStatutesMapped": False, "caseLawIncluded": False,
        },
        "preamble": {"id": "preamble", "text": preamble, "dateText": preamble_date, "sourceUrl": OFFICIAL_URL},
        "chapters": [{"num": n, "title": title, "articleIds": [a["id"] for a in articles if a["part"] == "main" and a["chapter"] == n]} for n, title in chapter_names.items()],
        "articles": articles, "references": references, "delegations": delegations,
        "statuteMentions": mentions, "reviews": reviews, "topics": topics,
        "limitations": list(LIMITATIONS),
    }
    if source_fingerprint(ROOT) != source_before:
        raise ValueError("Source changed while the evidence catalog was being built")
    validate_catalog(catalog)
    return catalog


def validate_catalog(catalog: dict) -> None:
    """Cross-record invariants independent of optional JSON Schema libraries."""
    articles = {a["id"]: a for a in catalog["articles"]}
    if len(articles) != len(catalog["articles"]):
        raise ValueError("Duplicate article IDs")
    for group in ("references", "delegations", "statuteMentions", "reviews", "topics"):
        identifiers = [row["id"] for row in catalog[group]]
        if len(set(identifiers)) != len(identifiers):
            raise ValueError(f"Duplicate {group} IDs")
    for group in ("references", "delegations", "statuteMentions"):
        for row in catalog[group]:
            origin = row["from"]
            article = articles[article_id(origin["part"], origin["article"])]
            para = next(p for p in article["paragraphs"] if p["num"] == origin["paragraph"])
            text = para["text"] if not origin["item"] else next(i["text"] for i in para["items"] if i["num"] == origin["item"])
            span = row["sourceSpan"]
            if text[span["start"]:span["end"]] != row["quote"]:
                raise ValueError(f"Quote offset mismatch: {row['id']}")
            if group == "references" and row["status"] == "present":
                if row["toArticle"] not in articles:
                    raise ValueError(f"Present reference has no article: {row['id']}")
                target = row["to"]
                target_article = articles[row["toArticle"]]
                if target["paragraph"] is not None:
                    target_para = next((p for p in target_article["paragraphs"] if p["num"] == target["paragraph"]), None)
                    if target_para is None or (target["item"] not in (0, None) and not any(i["num"] == target["item"] for i in target_para["items"])):
                        raise ValueError(f"Present reference has no paragraph/item: {row['id']}")
    for group in ("reviews", "topics", "chapters"):
        for row in catalog[group]:
            if not set(row["articleIds"]).issubset(articles):
                raise ValueError(f"Unknown article in {group}")
    for article in articles.values():
        for field, group in (("reviewIds", "reviews"), ("referenceIds", "references"), ("delegationIds", "delegations"), ("topicIds", "topics")):
            if not set(article[field]).issubset({row["id"] for row in catalog[group]}):
                raise ValueError(f"Unknown {field} in {article['id']}")
    if catalog["build"]["verification"] == "verified":
        report = catalog["build"]
        if not (report["commit"] and report["ciBuild"] == "success" and report["axiomAudit"] == "ok" and report["auditOk"]
                and report["sourceFingerprintMatches"] is True and report["sourceTreeSha256"] == report["currentSourceTreeSha256"]):
            raise ValueError("Unverified build must never be displayed as verified")


def article_bundle(catalog: dict, identifier: str) -> dict:
    article = next((row for row in catalog["articles"] if row["id"] == identifier), None)
    if article is None:
        raise KeyError(identifier)
    return {
        "schemaVersion": catalog["schemaVersion"], "source": catalog["source"], "build": catalog["build"],
        "article": article,
        "references": [r for r in catalog["references"] if r["fromArticle"] == identifier or r["toArticle"] == identifier],
        "delegations": [r for r in catalog["delegations"] if r["articleId"] == identifier],
        "reviews": [r for r in catalog["reviews"] if r["id"] in article["reviewIds"]],
        "topics": [r for r in catalog["topics"] if r["id"] in article["topicIds"]],
        "limitations": catalog["limitations"],
    }


def _write_json(path: Path, payload: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def write_catalog(stats: dict, out: Path) -> dict:
    catalog = build_catalog(stats)
    api = Path(out) / "api" / "v1"
    _write_json(api / "constitution.json", catalog)
    for article in catalog["articles"]:
        _write_json(api / "articles" / f"{article['id']}.json", article_bundle(catalog, article["id"]))
    schema = ROOT / "web" / "schema" / "evidence.schema.json"
    (api / "schema.json").write_text(schema.read_text(encoding="utf-8"), encoding="utf-8")
    _write_json(api / "article.schema.json", {"$schema": "https://json-schema.org/draft/2020-12/schema", "$ref": "schema.json#/$defs/articleBundle"})
    (Path(out) / "llms.txt").write_text((ROOT / "web" / "llms.txt").read_text(encoding="utf-8"), encoding="utf-8")
    return catalog


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stats", type=Path, help="An actual stats.py build report; omit for an unverified preview")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    stats = json.loads(args.stats.read_text(encoding="utf-8")) if args.stats else {}
    catalog = write_catalog(stats, args.out)
    print(json.dumps({"out": str(args.out), "coverage": catalog["coverage"], "verification": catalog["build"]["verification"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
