#!/usr/bin/env python3
"""Count this repository and write site/stats.json.

Run after a successful `scripts/check.sh`. The axiom-audit line is read from
the build log (`.lake/check.log`). Every published figure comes from a file
in the tree or from that log. The script exits non-zero if the log does not
show a successful build and audit, or if two readings of the same fact disagree.

Usage:
  python3 scripts/stats.py --log .lake/check.log --out site/stats.json
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

from build_identity import SCHEMA as SOURCE_FINGERPRINT_SCHEMA, source_fingerprint, verify_completed_log

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "KoreaConstitution"
CLASS_OF = {"provable": "A", "structureOnly": "B", "predicateOnly": "C"}
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped)\s+)*"
    r"(theorem|example|def|abbrev)\s+(\S+)"
)
AUDIT_OK_RE = re.compile(r"axiom audit ok:\s*(\d+)\s+constants")


def die(message: str) -> None:
    print(f"stats.py: {message}", file=sys.stderr)
    raise SystemExit(1)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def between(text: str, start: str, end: str) -> str:
    i = text.find(start)
    if i < 0:
        die(f"missing start marker {start!r}")
    j = text.find(end, i + len(start))
    if j < 0:
        die(f"missing end marker {end!r}")
    return text[i:j]


def repo_slug() -> str:
    env = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if env:
        return env
    try:
        url = subprocess.check_output(
            ["git", "remote", "get-url", "origin"], cwd=ROOT, text=True
        ).strip()
    except (subprocess.CalledProcessError, FileNotFoundError):
        return ""
    match = re.search(r"github\.com[:/]([^/\s]+/[^/\s]+?)(?:\.git)?$", url)
    return match.group(1) if match else ""


def git_sha() -> str:
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()


def lean_version() -> tuple[str, str]:
    raw = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    match = re.search(r"(\d+\.\d+\.\d+)", raw)
    if not match:
        die(f"could not read a Lean version from lean-toolchain ({raw!r})")
    return match.group(1), raw


def load_classification() -> list[dict[str, str]]:
    with (ROOT / "source" / "classification.csv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    numbers = [int(row["조"]) for row in rows]
    if numbers != list(range(1, len(rows) + 1)):
        die("classification.csv article numbers are not 1..N in order")
    return rows


def load_reclassification() -> list[dict[str, str]]:
    with (ROOT / "source" / "reclassification.csv").open(encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def class_counts(rows: list[dict[str, str]], field: str = "분류") -> dict[str, int]:
    counts = Counter(row[field] for row in rows)
    return {key: counts.get(key, 0) for key in ("A", "B", "C")}


def articles_block(rows: list[dict[str, str]], reclass: list[dict[str, str]]) -> dict:
    current = {int(row["조"]): row["분류"] for row in rows}
    before = dict(current)
    adopted = rejected = 0
    for row in reclass:
        number = int(row["조"])
        decision = row["결정"]
        if number not in current:
            die(f"reclassification.csv names article {number}, which is not in classification.csv")
        if decision == "채택":
            adopted += 1
            if current[number] != row["새 분류"]:
                die(f"article {number} is {current[number]} in classification.csv, not the adopted class {row['새 분류']}")
            before[number] = row["이전"]
        elif decision == "기각":
            rejected += 1
            if current[number] != row["이전"] or current[number] != row["새 분류"]:
                die(f"rejected article {number} does not still have its previous class")
        else:
            die(f"unknown reclassification decision {decision!r}")
    if adopted + rejected != len(reclass):
        die("reclassification decisions were not all counted")

    chapters = []
    for name in dict.fromkeys(row["장"] for row in rows):
        group = [row for row in rows if row["장"] == name]
        numbers = [int(row["조"]) for row in group]
        counts = class_counts(group)
        chapters.append({
            "name": name,
            "kind": "main",
            "first": min(numbers),
            "last": max(numbers),
            "A": counts["A"],
            "B": counts["B"],
            "C": counts["C"],
            "total": len(group),
        })

    before_rows = [{"분류": before[int(row["조"])]} for row in rows]
    return {
        "main": len(rows),
        "classes": class_counts(rows),
        "classesBefore": class_counts(before_rows),
        "chapters": chapters,
    }, {"proposals": len(reclass), "adopted": adopted, "rejected": rejected}


def addenda_classes() -> tuple[dict[str, int], int, int, int]:
    text = read(LEAN / "Text" / "Classification.lean")
    block = between(text, "def addendaClasses", "end KoreaConstitution.Text")
    found = re.findall(r"\(\s*(\d+)\s*,\s*\.(provable|structureOnly|predicateOnly)\s*\)", block)
    if not found:
        die("addendaClasses has no entries")
    numbers = [int(number) for number, _ in found]
    if numbers != list(range(min(numbers), max(numbers) + 1)):
        die("addenda article numbers have a gap")
    counts = Counter(CLASS_OF[kind] for _, kind in found)
    classes = {key: counts.get(key, 0) for key in ("A", "B", "C")}
    return classes, len(found), min(numbers), max(numbers)


def iter_decl_lines(text: str):
    lines = text.splitlines()
    index = 0
    while index < len(lines):
        raw = lines[index]
        stripped = raw.strip()
        if stripped.startswith("@["):
            parts = [stripped]
            while "]" not in parts[-1] and index + 1 < len(lines):
                index += 1
                parts.append(lines[index].strip())
            joined = " ".join(parts)
            match = DECL_RE.match(joined)
            if match:
                yield match.group(1), match.group(2), lines[index], index, lines
                index += 1
                continue
            index += 1
            if index >= len(lines):
                break
            raw = lines[index]
            stripped = raw.strip()
        match = DECL_RE.match(stripped)
        if match and not raw.startswith((" ", "\t")):
            yield match.group(1), match.group(2), raw, index, lines
        index += 1


def signature_at(lines: list[str], index: int) -> str:
    """The declaration head, stopping before `:=`, `where`, or a pattern-match arm."""
    chunk = [lines[index]]
    if ":=" not in lines[index] and not re.search(r"\bwhere\b", lines[index]):
        cursor = index + 1
        while cursor < len(lines) and cursor < index + 12:
            stripped = lines[cursor].strip()
            if not stripped or stripped.startswith("|") or not lines[cursor].startswith((" ", "\t")):
                break
            chunk.append(lines[cursor])
            if ":=" in lines[cursor] or re.search(r"\bwhere\b", lines[cursor]):
                break
            cursor += 1
    text = " ".join(part.strip() for part in chunk)
    text = text.split(":=", 1)[0]
    return re.split(r"\bwhere\b", text, maxsplit=1)[0]


def return_type(signature: str) -> str:
    # The return type is the text after the last top-level colon.
    depth = 0
    last = None
    for index, char in enumerate(signature):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            last = index
    if last is None:
        return ""
    return signature[last + 1:].strip()


def body_until_next_decl(lines: list[str], index: int) -> str:
    collected = [lines[index]]
    cursor = index + 1
    while cursor < len(lines):
        stripped = lines[cursor].strip()
        if stripped.startswith("@[") or DECL_RE.match(stripped) and not lines[cursor].startswith((" ", "\t")):
            break
        if lines[cursor].startswith(("inductive ", "structure ", "namespace ", "end ", "section")):
            break
        collected.append(lines[cursor])
        cursor += 1
    text = "\n".join(collected)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return text


def area_of(relative: str) -> str:
    if relative.endswith("Consistency.lean"):
        return "Consistency"
    if relative.endswith("Conditional.lean"):
        return "Conditional"
    if "/Core/" in relative:
        return "Core"
    if "/Text/" in relative:
        return "Text"
    if "/Chapters/" in relative:
        return "Chapters"
    if "/Interface/" in relative:
        return "Interface"
    return "Other"


def chapter_key(relative: str):
    match = re.search(r"Ch(\d+)", relative)
    if match:
        return int(match.group(1))
    if relative.endswith("/Addenda.lean") or relative.endswith("Addenda.lean"):
        return "addenda"
    return None


def count_declarations() -> dict:
    theorems = Counter()
    by_chapter: Counter = Counter()
    examples = examples_line = examples_body = guards = open_norms = delegated = 0
    consistency = conditional = 0
    for path in sorted(LEAN.rglob("*.lean")):
        text = read(path)
        relative = str(path.relative_to(ROOT))
        lines = text.splitlines()
        guards += len(re.findall(r"(?m)^#guard\b", text))
        for kind, _name, raw, index, _lines in iter_decl_lines(text):
            if kind == "theorem":
                theorems[area_of(relative)] += 1
                if path.name == "Consistency.lean":
                    consistency += 1
                if path.name in ("Hypotheses.lean", "Conditional.lean"):
                    conditional += 1
                key = chapter_key(relative)
                if key is not None:
                    by_chapter[key] += 1
            elif kind == "example":
                examples += 1
                if re.search(r"\bby\s+decide\b", raw):
                    examples_line += 1
                if re.search(r"\bdecide\b", body_until_next_decl(lines, index)):
                    examples_body += 1
            elif kind in ("def", "abbrev"):
                returned = return_type(signature_at(lines, index))
                if returned == "OpenNorm":
                    open_norms += 1
                elif returned == "Delegated" or returned.startswith("Delegated ") or returned.startswith("Delegated("):
                    delegated += 1
    area_names = ("Core", "Text", "Chapters", "Consistency", "Conditional", "Interface", "Other")
    areas = {name: theorems.get(name, 0) for name in area_names}
    total = sum(areas.values())
    if areas["Other"]:
        die(f"theorems outside Core/Text/Chapters/Consistency/Conditional/Interface: {areas['Other']}")
    counted = sum(areas[name] for name in area_names if name != "Other")
    if total != counted:
        die("theorem area counts do not add up")
    if consistency != areas["Consistency"]:
        die("consistency theorem count does not match the file")
    return {
        "theorems": total,
        "theoremsByArea": {name: areas[name] for name in area_names if name != "Other"},
        "consistencyTheorems": consistency,
        "conditionalTheorems": conditional,
        "theoremsByChapter": {str(key): by_chapter[key] for key in sorted(by_chapter, key=lambda item: (isinstance(item, str), item))},
        "examples": examples,
        "examplesDecideOnDeclaration": examples_line,
        "examplesUsingDecide": examples_body,
        "guards": guards,
        "openNorms": open_norms,
        "delegated": delegated,
    }


def count_generated() -> dict:
    data = read(LEAN / "Text" / "Data.lean")
    delegations = read(LEAN / "Text" / "Delegations.lean")
    checks = read(LEAN / "Text" / "Checks.lean")
    main = between(data, "def mainArticles", "def addendaHeader")
    paragraphs = main.count("items :=")
    items = len(re.findall(r"\{ num :=", main)) - paragraphs
    sites = between(delegations, "def delegationSites", "def statuteMentions").count("{ part :=")
    mentions = between(delegations, "def statuteMentions", "end KoreaConstitution.Text").count("{ part :=")

    def literal(pattern: str, label: str) -> int:
        match = re.search(pattern, data if "expected" in pattern else checks)
        if not match:
            die(f"missing {label}")
        return int(match.group(1))

    expected_paragraphs = literal(r"def expectedParagraphs\s*:\s*Nat\s*:=\s*(\d+)", "expectedParagraphs")
    expected_items = literal(r"def expectedItems\s*:\s*Nat\s*:=\s*(\d+)", "expectedItems")
    # expected* live in Data.lean; the helper above looks at `data` when the pattern contains expected.
    site_literal = int(re.search(r"theorem delegation_site_total\s*:\s*delegationSites\.length\s*=\s*(\d+)", checks).group(1))
    mention_literal = int(re.search(r"theorem statute_mention_total\s*:\s*statuteMentions\.length\s*=\s*(\d+)", checks).group(1))
    if paragraphs != expected_paragraphs:
        die(f"paragraph count {paragraphs} != expectedParagraphs {expected_paragraphs}")
    if items != expected_items:
        die(f"item count {items} != expectedItems {expected_items}")
    if sites != site_literal:
        die(f"delegation sites {sites} != delegation_site_total {site_literal}")
    if mentions != mention_literal:
        die(f"statute mentions {mentions} != statute_mention_total {mention_literal}")

    constitution = read(ROOT / "source" / "constitution.txt")
    start = constitution.find("제1조")
    end = constitution.find("부칙")
    if start < 0 or end < 0 or start > end:
        die("could not slice the main text out of source/constitution.txt")
    return {
        "paragraphs": paragraphs,
        "items": items,
        "delegationSites": sites,
        "statuteMentions": mentions,
        "mainCharacters": end - start,
    }


def parse_log(path: Path, *, root: Path = ROOT) -> dict:
    if not path.is_file():
        die(f"build log not found: {path}")
    log = read(path)
    try:
        identity = verify_completed_log(log, root)
    except (ValueError, OSError) as exc:
        die(str(exc))
    oks = AUDIT_OK_RE.findall(log)
    if not oks:
        die("build log has no 'axiom audit ok' line")
    if "axiom audit failed" in log or "declaration uses" in log:
        die("build log reports an axiom-audit failure")
    if "Build completed successfully" not in log:
        die("build log does not say the build completed successfully")
    constants = int(oks[-1])
    raw = f"axiom audit ok: {constants} constants"
    for source_line in log.splitlines():
        if "axiom audit ok:" in source_line:
            raw = source_line.strip()
    return {"ok": True, "constants": constants, "line": raw, **identity}


def review_snapshot(repository: str) -> dict:
    """Count open issues labeled 상태:미검토.

    Uses GITHUB_TOKEN when CI provides it. A missing token or a failed request
    leaves the count empty and does not fail the stats build.
    """
    query = "is:issue is:open label:상태:미검토"
    snapshot = {
        "openUnreviewed": None,
        "label": "상태:미검토",
        "unavailable": True,
        "queryUrl": "",
    }
    if repository:
        snapshot["queryUrl"] = "https://github.com/" + repository + "/issues?q=" + urllib.parse.quote(query)
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not token or not repository:
        return snapshot
    counted = 0
    page = 1
    try:
        while page <= 10:
            url = (
                "https://api.github.com/repos/"
                + repository
                + "/issues?state=open&per_page=100&page="
                + str(page)
                + "&labels="
                + urllib.parse.quote("상태:미검토")
            )
            request = urllib.request.Request(
                url,
                headers={
                    "Authorization": "Bearer " + token,
                    "Accept": "application/vnd.github+json",
                    "User-Agent": "korea-constitution-lean-stats",
                    "X-GitHub-Api-Version": "2022-11-28",
                },
            )
            with urllib.request.urlopen(request, timeout=20) as response:
                payload = json.loads(response.read().decode("utf-8"))
            if not isinstance(payload, list):
                raise RuntimeError("issues response was not a list")
            counted += sum(1 for item in payload if "pull_request" not in item)
            if len(payload) < 100:
                break
            page += 1
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, RuntimeError) as exc:
        print(f"stats.py: review count skipped ({exc})", file=sys.stderr)
        return snapshot
    snapshot["openUnreviewed"] = counted
    snapshot["unavailable"] = False
    return snapshot


def run_url(repository: str) -> str:
    run_id = os.environ.get("GITHUB_RUN_ID", "").strip()
    if not repository or not run_id:
        return ""
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com").rstrip("/")
    return f"{server}/{repository}/actions/runs/{run_id}"


def main() -> None:
    parser = argparse.ArgumentParser(description="Write site/stats.json from the repository and a build log.")
    parser.add_argument("--log", type=Path, help="path to the lake build log")
    parser.add_argument("--preview", action="store_true", help="build an explicitly UNVERIFIED local preview without a Lean log")
    parser.add_argument("--out", required=True, type=Path, help="stats.json output path")
    args = parser.parse_args()
    if args.preview and args.log:
        die("--preview and --log are mutually exclusive")
    if not args.preview and not args.log:
        die("--log is required unless --preview is explicit")

    source_before = source_fingerprint()

    version, toolchain = lean_version()
    rows = load_classification()
    reclass = load_reclassification()
    articles, reclass_counts = articles_block(rows, reclass)
    addenda_counts, addenda_n, addenda_first, addenda_last = addenda_classes()
    articles["addenda"] = addenda_n
    articles["addendaFirst"] = addenda_first
    articles["addendaLast"] = addenda_last
    articles["addendaClasses"] = addenda_counts
    declarations = count_declarations()
    for chapter in articles["chapters"]:
        number = chapter["first"]
        # Chapter number is the leading digits of '제N장 ...', taken from the CSV name.
        match = re.search(r"제(\d+)장", chapter["name"])
        if not match:
            die(f"chapter name has no number: {chapter['name']}")
        key = match.group(1)
        chapter["theorems"] = declarations["theoremsByChapter"].get(key, 0)
    addenda_theorems = declarations["theoremsByChapter"].get("addenda", 0)
    generated = count_generated()
    audit = ({"ok": False, "constants": 0, "line": "로컬 미검증 미리보기: Lean 빌드·공리 감사 미실행"}
             if args.preview else parse_log(args.log))
    sha = "" if args.preview else audit["commit"]
    repository = repo_slug()
    units = len(list((LEAN / "Chapters").glob("*.lean")))
    payload = {
        "repository": repository,
        "leanVersion": version,
        "leanToolchain": toolchain,
        "commit": sha,
        "commitShort": sha[:7],
        "builtAt": datetime.now(timezone.utc).replace(microsecond=0).isoformat(),
        "runUrl": run_url(repository),
        "sourceTreeSha256": source_before,
        "sourceFingerprintSchema": SOURCE_FINGERPRINT_SCHEMA,
        "ci": {"build": "not_run" if args.preview else "success", "axiomAudit": "ok" if audit["ok"] else "not_run" if args.preview else "failed"},
        "articles": articles,
        "declarations": {key: value for key, value in declarations.items() if key != "theoremsByChapter"},
        "generated": generated,
        "reclassification": reclass_counts,
        "review": {"unavailable": True, "openUnreviewed": None} if args.preview else review_snapshot(repository),
        "audit": audit,
        "units": units,
        "addendaTheorems": addenda_theorems,
    }
    class_total = sum(articles["classes"].values())
    if class_total != articles["main"]:
        die("class counts do not add up to the article count")
    before_total = sum(articles["classesBefore"].values())
    if before_total != articles["main"]:
        die("pre-reclassification class counts do not add up")
    chapter_total = sum(chapter["total"] for chapter in articles["chapters"])
    if chapter_total != articles["main"]:
        die("chapter sizes do not add up to the article count")
    theorem_sum = sum(declarations["theoremsByArea"].values())
    if theorem_sum != declarations["theorems"]:
        die("theorem counts do not add up")
    if source_fingerprint() != source_before:
        die("source changed while stats were being computed; rerun the build checks")
    if not args.preview and git_sha() != sha:
        die("checkout commit changed while stats were being computed; rerun the build checks")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"wrote {args.out}: theorems={declarations['theorems']} "
        f"A/B/C={articles['classes']['A']}/{articles['classes']['B']}/{articles['classes']['C']} "
        f"audit={audit['constants']}",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
