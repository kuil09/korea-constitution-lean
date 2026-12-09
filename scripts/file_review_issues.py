#!/usr/bin/env python3
"""Create the review labels and file scripts/review_backlog.json as GitHub issues.

Idempotent: an issue whose body contains `<!-- review-key: KEY -->` is not
created again. The tracking issue is rebuilt from the issues that exist.

Requires GITHUB_TOKEN with issues:write and GITHUB_REPOSITORY=owner/name.
Without a token the script exits 0 so a local check does not fail.
"""

from __future__ import annotations

import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BACKLOG = ROOT / "scripts" / "review_backlog.json"
MARKER = re.compile(r"<!-- review-key: ([A-Za-z0-9_-]+) -->")
INDEX_KEY = "index"
INDEX_TITLE = "검토 현황 (Review index)"
DISCUSSION_MARKER = re.compile(r"<!-- discussion-key: ([A-Za-z0-9_-]+) -->")
RELATED_RE = re.compile(
    r"<!-- related-discussions -->.*?<!-- /related-discussions -->", re.S
)
CATEGORY_ORDER = ["Announcements", "Q&A", "Ideas", "Polls", "General", "Show and tell"]

LABELS = [
    ("검토:해석가정", "FBCA04", "Interpretation assumption"),
    ("검토:법률값", "1D76DB", "Value taken from a statute, unverified"),
    ("검토:분류", "D93F0B", "A/B/C classification judgment"),
    ("검토:번역충실성", "5319E7", "Does the Lean statement faithfully render the text"),
    ("검토:조문충돌", "B60205", "Conflict between provisions or with statutes"),
    ("검토:범위밖", "C5DEF5", "Out of scope, for example Civil Act period counting"),
    ("상태:미검토", "EDEDED", "Not yet reviewed"),
    ("상태:검토중", "FEF2C0", "Under review"),
    ("상태:확인됨", "0E8A16", "Confirmed"),
    ("상태:수정필요", "E99695", "Needs a change"),
    ("장:01", "0052CC", "Chapter 1, general provisions"),
    ("장:02", "006B75", "Chapter 2, rights and duties"),
    ("장:03", "0E8A16", "Chapter 3, National Assembly"),
    ("장:04", "1D76DB", "Chapter 4, executive"),
    ("장:05", "5319E7", "Chapter 5, courts"),
    ("장:06", "B60205", "Chapter 6, Constitutional Court"),
    ("장:07", "D93F0B", "Chapter 7, election management"),
    ("장:08", "FBCA04", "Chapter 8, local autonomy"),
    ("장:09", "C2E0C6", "Chapter 9, economy"),
    ("장:10", "BFD4F2", "Chapter 10, amendment"),
    ("장:부칙", "F9D0C4", "Addenda"),
]

KIND_ORDER = [
    "검토:해석가정",
    "검토:법률값",
    "검토:분류",
    "검토:번역충실성",
    "검토:조문충돌",
    "검토:범위밖",
]


class GitHub:
    def __init__(self, token: str, repository: str) -> None:
        self.token = token
        self.repository = repository

    def request(self, method: str, url: str, payload: dict | None = None) -> tuple[int, dict | list | str]:
        data = None if payload is None else json.dumps(payload, ensure_ascii=False).encode("utf-8")
        for attempt in range(6):
            request = urllib.request.Request(
                url,
                data=data,
                method=method,
                headers={
                    "Authorization": "Bearer " + self.token,
                    "Accept": "application/vnd.github+json",
                    "User-Agent": "korea-constitution-lean-review",
                    "X-GitHub-Api-Version": "2022-11-28",
                    "Content-Type": "application/json",
                },
            )
            try:
                with urllib.request.urlopen(request, timeout=60) as response:
                    raw = response.read().decode("utf-8")
                    parsed = json.loads(raw) if raw else {}
                    return response.status, parsed
            except urllib.error.HTTPError as exc:
                raw = exc.read().decode("utf-8", errors="replace")
                try:
                    parsed = json.loads(raw) if raw else {}
                except json.JSONDecodeError:
                    parsed = raw
                text = raw.lower()
                rate_limited = "rate limit" in text or "secondary rate" in text or "abuse detection" in text
                retryable = exc.code in (429, 502, 503) or (exc.code == 403 and rate_limited)
                if retryable and attempt < 5:
                    wait = 2 ** attempt * 5
                    retry_after = exc.headers.get("Retry-After") if exc.headers else None
                    if retry_after and retry_after.isdigit():
                        wait = max(wait, int(retry_after))
                    print(f"retry {exc.code} in {wait}s", file=sys.stderr)
                    time.sleep(wait)
                    continue
                return exc.code, parsed
            except urllib.error.URLError as exc:
                if attempt < 5:
                    wait = 2 ** attempt * 5
                    print(f"retry network error in {wait}s ({exc})", file=sys.stderr)
                    time.sleep(wait)
                    continue
                return 0, str(exc)
        return 0, "retries exhausted"


def die(message: str) -> None:
    print(f"file_review_issues.py: {message}", file=sys.stderr)
    raise SystemExit(1)


def ensure_labels(gh: GitHub) -> None:
    for name, color, description in LABELS:
        status, body = gh.request(
            "POST",
            f"https://api.github.com/repos/{gh.repository}/labels",
            {"name": name, "color": color, "description": description},
        )
        if status in (200, 201):
            print(f"label created: {name}")
            continue
        if status == 422:
            quoted = urllib.parse.quote(name, safe="")
            status, body = gh.request(
                "PATCH",
                f"https://api.github.com/repos/{gh.repository}/labels/{quoted}",
                {"color": color, "description": description, "new_name": name},
            )
            if status not in (200, 201):
                die(f"could not update label {name}: {status} {body}")
            print(f"label updated: {name}")
            continue
        die(f"could not create label {name}: {status} {body}")


def existing_issues(gh: GitHub) -> dict[str, dict]:
    found: dict[str, dict] = {}
    page = 1
    while page <= 20:
        status, body = gh.request(
            "GET",
            f"https://api.github.com/repos/{gh.repository}/issues?state=all&per_page=100&page={page}",
        )
        if status != 200 or not isinstance(body, list):
            die(f"could not list issues: {status} {body}")
        if not body:
            break
        for item in body:
            if "pull_request" in item:
                continue
            match = MARKER.search(item.get("body") or "")
            if match:
                found[match.group(1)] = item
        if len(body) < 100:
            break
        page += 1
    return found


def label_names(issue: dict) -> list[str]:
    names = []
    for label in issue.get("labels") or []:
        names.append(label["name"] if isinstance(label, dict) else label)
    return names


def desired_labels(item: dict, current: dict | None) -> list[str]:
    remote = label_names(current) if current else []
    status = [name for name in remote if name.startswith("상태:")]
    if not status:
        status = [name for name in item["labels"] if name.startswith("상태:")] or ["상태:미검토"]
    rest = [name for name in item["labels"] if not name.startswith("상태:")]
    return rest + status[:1]


def compose_body(key: str, source: str, remote: str | None) -> str:
    body = f"<!-- review-key: {key} -->\n\n" + source.rstrip() + "\n"
    if remote:
        match = RELATED_RE.search(remote)
        if match:
            body = body.rstrip() + "\n\n" + match.group(0) + "\n"
    return body


def list_discussions(gh: GitHub) -> list[dict]:
    owner, _, name = gh.repository.partition("/")
    found: list[dict] = []
    cursor = None
    while True:
        status, body = gh.request(
            "POST",
            "https://api.github.com/graphql",
            {
                "query": """
                  query($owner: String!, $name: String!, $cursor: String) {
                    repository(owner: $owner, name: $name) {
                      discussions(first: 50, after: $cursor) {
                        pageInfo { hasNextPage endCursor }
                        nodes { number title url body category { name } }
                      }
                    }
                  }
                """,
                "variables": {"owner": owner, "name": name, "cursor": cursor},
            },
        )
        if status != 200 or not isinstance(body, dict) or body.get("errors"):
            die(f"could not list discussions: {status} {body}")
        connection = body["data"]["repository"]["discussions"]
        for node in connection["nodes"]:
            match = DISCUSSION_MARKER.search(node.get("body") or "")
            if not match:
                continue
            found.append({
                "key": match.group(1),
                "number": node["number"],
                "title": node["title"],
                "url": node["url"],
                "category": (node.get("category") or {}).get("name") or "",
            })
        if not connection["pageInfo"]["hasNextPage"]:
            return found
        cursor = connection["pageInfo"]["endCursor"]


def index_body(rows: list[dict], discussions: list[dict]) -> str:
    lines = [
        "<!-- review-key: index -->",
        "",
        "법적 판단이 필요한 선택을 모은 색인이다. 예 또는 아니오로 닫는 확인은 이슈, 여러 읽기가 남는 해석은 토론이다. 절차는 [docs/REVIEW.md](https://github.com/kuil09/korea-constitution-lean/blob/main/docs/REVIEW.md)에 있다.",
        "",
        "이슈 필터 예: `is:issue is:open label:상태:미검토 label:검토:번역충실성 label:장:03`",
        "",
        "상태는 하나만 둔다. `상태:미검토`에서 시작해, 읽는 동안 `상태:검토중`, 예이면 `상태:확인됨` 후 닫고, 아니오이면 `상태:수정필요`로 열어 둔다.",
        "",
        "한 이슈가 종류 라벨을 둘 가지면 아래 이슈 목록에 두 번 나온다. 토론 번호는 이슈 번호와 따로 매겨지므로 토론은 주소로 연다.",
        "",
    ]
    by_label: dict[str, list[dict]] = {label: [] for label in KIND_ORDER}
    for row in rows:
        for label in row["labels"]:
            if label in by_label:
                by_label[label].append(row)
    for label in KIND_ORDER:
        group = by_label[label]
        lines.append(f"## {label} ({len(group)})")
        lines.append("")
        if not group:
            lines.append("해당 이슈 없음.")
            lines.append("")
            continue
        for row in sorted(group, key=lambda item: item["number"]):
            lines.append(f"- #{row['number']} {row['title']}")
        lines.append("")
    lines.append("## 토론")
    lines.append("")
    by_category: dict[str, list[dict]] = {}
    for item in discussions:
        by_category.setdefault(item["category"], []).append(item)
    order = [name for name in CATEGORY_ORDER if name in by_category]
    order += sorted(name for name in by_category if name not in CATEGORY_ORDER)
    if not order:
        lines.append("아직 올라온 검토 토론이 없다.")
        lines.append("")
    for name in order:
        group = by_category[name]
        lines.append(f"### {name} ({len(group)})")
        lines.append("")
        for item in sorted(group, key=lambda row: row["number"]):
            lines.append(f"- [{item['title']}]({item['url']})")
        lines.append("")
    lines.append(
        f"개별 이슈 {len(rows)}건. 토론 {len(discussions)}건. 색인 자신은 세지 않는다."
    )
    lines.append("")
    return "\n".join(lines)


def write_index(gh: GitHub) -> dict:
    have = existing_issues(gh)
    rows = [
        {"number": item["number"], "title": item["title"], "labels": label_names(item)}
        for key, item in have.items()
        if key != INDEX_KEY
    ]
    discussions = list_discussions(gh)
    body = index_body(rows, discussions)
    current = have.get(INDEX_KEY)
    if current:
        status, updated = gh.request(
            "PATCH",
            f"https://api.github.com/repos/{gh.repository}/issues/{current['number']}",
            {"title": INDEX_TITLE, "body": body},
        )
        if status not in (200, 201) or not isinstance(updated, dict):
            die(f"could not update index: {status} {updated}")
        index = updated
        print(f"updated index #{index['number']}")
    else:
        status, index = gh.request(
            "POST",
            f"https://api.github.com/repos/{gh.repository}/issues",
            {"title": INDEX_TITLE, "body": body},
        )
        if status not in (200, 201) or not isinstance(index, dict):
            die(f"could not create index: {status} {index}")
        print(f"created index #{index['number']}")
    pin_status, pin_body = gh.request(
        "POST",
        "https://api.github.com/graphql",
        {
            "query": "mutation($id:ID!){ pinIssue(input:{issueId:$id}){ issue { number } } }",
            "variables": {"id": index["node_id"]},
        },
    )
    if pin_status == 200 and isinstance(pin_body, dict) and not pin_body.get("errors"):
        print(f"pinned #{index['number']}")
    else:
        print(f"pin skipped: {pin_status} {pin_body}", file=sys.stderr)
    return index


def main() -> None:
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    repository = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if not token or not repository:
        print("file_review_issues.py: GITHUB_TOKEN or GITHUB_REPOSITORY missing; skip")
        return
    if not BACKLOG.is_file():
        die(f"missing {BACKLOG}")
    backlog = json.loads(BACKLOG.read_text(encoding="utf-8"))
    items = backlog["issues"]
    keys = [item["key"] for item in items]
    if len(keys) != len(set(keys)):
        die("duplicate review keys in the backlog")
    if INDEX_KEY in keys:
        die("the backlog must not contain the index key; the filer writes that issue")

    gh = GitHub(token, repository)
    ensure_labels(gh)
    have = existing_issues(gh)
    filed: list[dict] = []

    for item in items:
        key = item["key"]
        if key in have:
            current = have[key]
            desired_body = compose_body(key, item["body"], current.get("body"))
            labels = desired_labels(item, current)
            payload = {}
            if current.get("title") != item["title"]:
                payload["title"] = item["title"]
            if (current.get("body") or "").strip() != desired_body.strip():
                payload["body"] = desired_body
            if set(label_names(current)) != set(labels):
                payload["labels"] = labels
            if payload:
                status, updated = gh.request(
                    "PATCH",
                    f"https://api.github.com/repos/{repository}/issues/{current['number']}",
                    payload,
                )
                if status not in (200, 201) or not isinstance(updated, dict):
                    die(f"could not update {key}: {status} {updated}")
                print(f"updated #{current['number']} {key}")
                time.sleep(0.4)
            else:
                print(f"exists #{current['number']} {key}")
            filed.append({
                "key": key,
                "number": current["number"],
                "title": item["title"],
                "url": current["html_url"],
                "node_id": current["node_id"],
                "labels": labels,
            })
            continue
        body = compose_body(key, item["body"], None)
        status, created = gh.request(
            "POST",
            f"https://api.github.com/repos/{repository}/issues",
            {"title": item["title"], "body": body, "labels": item["labels"]},
        )
        if status not in (200, 201) or not isinstance(created, dict):
            die(f"could not create {key}: {status} {created}")
        print(f"created #{created['number']} {key}")
        filed.append({
            "key": key,
            "number": created["number"],
            "title": created["title"],
            "url": created["html_url"],
            "node_id": created["node_id"],
            "labels": item["labels"],
        })
        time.sleep(0.8)

    index = write_index(gh)
    report = {
        "index": {"number": index["number"], "url": index["html_url"]},
        "issues": filed,
    }
    Path("review-filed.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(f"filed {len(filed)} review issues; index {index['html_url']}")


if __name__ == "__main__":
    main()
