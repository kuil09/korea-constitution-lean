#!/usr/bin/env python3
"""File scripts/review_discussions.json as GitHub discussions.

Uses the repository's existing discussion categories. It does not create
categories. Idempotent via `<!-- discussion-key: KEY -->`.

Requires GITHUB_TOKEN with discussions:write and issues:write, and
GITHUB_REPOSITORY=owner/name. Without a token the script exits 0.
"""

from __future__ import annotations

import json
import os
import sys
import time
from collections import defaultdict
from pathlib import Path

from file_review_issues import (
    DISCUSSION_MARKER,
    RELATED_RE,
    GitHub,
    die,
    existing_issues,
    write_index,
)

ROOT = Path(__file__).resolve().parent.parent
BACKLOG = ROOT / "scripts" / "review_discussions.json"
ANNOUNCEMENT_KEY = "announce-review"


def graphql(gh: GitHub, query: str, variables: dict) -> dict:
    status, body = gh.request(
        "POST",
        "https://api.github.com/graphql",
        {"query": query, "variables": variables},
    )
    if status != 200 or not isinstance(body, dict) or body.get("errors"):
        die(f"GraphQL failed: {status} {body}")
    return body["data"]


def categories(gh: GitHub) -> tuple[str, dict[str, str]]:
    owner, _, name = gh.repository.partition("/")
    data = graphql(
        gh,
        """
        query($owner: String!, $name: String!) {
          repository(owner: $owner, name: $name) {
            id
            discussionCategories(first: 20) {
              nodes { id name }
            }
          }
        }
        """,
        {"owner": owner, "name": name},
    )
    repository = data["repository"]
    found = {node["name"]: node["id"] for node in repository["discussionCategories"]["nodes"]}
    return repository["id"], found


def existing_discussions(gh: GitHub) -> dict[str, dict]:
    owner, _, name = gh.repository.partition("/")
    found: dict[str, dict] = {}
    cursor = None
    while True:
        data = graphql(
            gh,
            """
            query($owner: String!, $name: String!, $cursor: String) {
              repository(owner: $owner, name: $name) {
                discussions(first: 50, after: $cursor) {
                  pageInfo { hasNextPage endCursor }
                  nodes { id number title url body }
                }
              }
            }
            """,
            {"owner": owner, "name": name, "cursor": cursor},
        )
        connection = data["repository"]["discussions"]
        for node in connection["nodes"]:
            match = DISCUSSION_MARKER.search(node.get("body") or "")
            if not match:
                continue
            found[match.group(1)] = node
        if not connection["pageInfo"]["hasNextPage"]:
            return found
        cursor = connection["pageInfo"]["endCursor"]


def issue_links(keys: list[str], issues: dict[str, dict]) -> str:
    if not keys:
        return "연결된 확인 이슈는 아직 없다. 읽기가 정해지면 그 선언을 고칠지 예 또는 아니오로 묻는 이슈를 열고, 그 이슈와 이 토론을 서로 가리키게 한다."
    lines = []
    for key in keys:
        if key not in issues:
            die(f"discussion refers to unknown issue key {key}")
        item = issues[key]
        lines.append(f"- [{item['title']}]({item['html_url']}) (`{key}`, #{item['number']})")
    return "\n".join(lines)


def comment_exists(gh: GitHub, number: int, key: str) -> bool:
    status, body = gh.request(
        "GET",
        f"https://api.github.com/repos/{gh.repository}/issues/{number}/comments?per_page=100",
    )
    if status != 200 or not isinstance(body, list):
        die(f"could not list comments on #{number}: {status} {body}")
    marker = f"<!-- discussion-link: {key} -->"
    return any(marker in (item.get("body") or "") for item in body)


def main() -> None:
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    repository = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if not token or not repository:
        print("file_review_discussions.py: GITHUB_TOKEN or GITHUB_REPOSITORY missing; skip")
        return
    if not BACKLOG.is_file():
        die(f"missing {BACKLOG}")
    items = json.loads(BACKLOG.read_text(encoding="utf-8"))["discussions"]
    keys = [item["key"] for item in items]
    if len(keys) != len(set(keys)):
        die("duplicate discussion keys")

    gh = GitHub(token, repository)
    repository_id, category_ids = categories(gh)
    missing = sorted({item["category"] for item in items} - set(category_ids))
    if missing:
        die(
            "discussion category is not on this repository: "
            + ", ".join(missing)
            + ". Existing categories: "
            + ", ".join(sorted(category_ids))
            + ". This script does not create categories."
        )

    issues = existing_issues(gh)
    have = existing_discussions(gh)
    filed: list[dict] = []
    for item in items:
        key = item["key"]
        body = (
            f"<!-- discussion-key: {key} -->\n\n"
            + item["body"].replace("{{issues}}", issue_links(item.get("issues") or [], issues)).rstrip()
            + "\n"
        )
        if key in have:
            current = have[key]
            if (current.get("body") or "").strip() != body.strip():
                graphql(
                    gh,
                    """
                    mutation($id: ID!, $body: String!) {
                      updateDiscussion(input: {discussionId: $id, body: $body}) {
                        discussion { number }
                      }
                    }
                    """,
                    {"id": current["id"], "body": body},
                )
                print(f"updated discussion #{current['number']} {key}")
                time.sleep(0.4)
            else:
                print(f"exists discussion #{current['number']} {key}")
            filed.append({"key": key, "number": current["number"], "url": current["url"], "title": item["title"]})
            continue
        data = graphql(
            gh,
            """
            mutation($id: ID!, $category: ID!, $title: String!, $body: String!) {
              createDiscussion(input: {repositoryId: $id, categoryId: $category, title: $title, body: $body}) {
                discussion { id number url title }
              }
            }
            """,
            {
                "id": repository_id,
                "category": category_ids[item["category"]],
                "title": item["title"],
                "body": body,
            },
        )
        created = data["createDiscussion"]["discussion"]
        print(f"created discussion #{created['number']} {key} {created['url']}")
        filed.append({"key": key, "number": created["number"], "url": created["url"], "title": created["title"]})
        have[key] = created
        time.sleep(0.8)

    by_issue: dict[str, list[dict]] = defaultdict(list)
    for item, posted in zip(items, filed):
        for issue_key in item.get("issues") or []:
            by_issue[issue_key].append(posted)

    for issue_key, posts in by_issue.items():
        issue = issues[issue_key]
        links = "\n".join(f"- [{post['title']}]({post['url']})" for post in posts)
        block = (
            "<!-- related-discussions -->\n\n"
            "## 관련 토론\n\n"
            + links
            + "\n\n"
            "여러 읽기가 가능한 해석은 위 토론에서 다룬다. 이 이슈는 예 또는 아니오로 닫는 확인만 한다. "
            "토론에서 읽기가 정해지면, 그 읽기를 코드에 반영할지를 묻는 이슈를 새로 열거나 이 이슈에 그 질문을 적고, 양쪽이 서로를 가리키게 한다.\n\n"
            "<!-- /related-discussions -->"
        )
        body = issue.get("body") or ""
        if RELATED_RE.search(body):
            new_body = RELATED_RE.sub(block, body)
        else:
            new_body = body.rstrip() + "\n\n" + block + "\n"
        if new_body.strip() != body.strip():
            status, updated = gh.request(
                "PATCH",
                f"https://api.github.com/repos/{repository}/issues/{issue['number']}",
                {"body": new_body},
            )
            if status not in (200, 201):
                die(f"could not link discussions on {issue_key}: {status} {updated}")
            print(f"linked discussions on #{issue['number']} {issue_key}")
            time.sleep(0.4)
        for post in posts:
            if comment_exists(gh, issue["number"], post["key"]):
                continue
            comment = (
                f"<!-- discussion-link: {post['key']} -->\n\n"
                f"이 확인과 연결된 토론: [{post['title']}]({post['url']})\n"
            )
            status, created = gh.request(
                "POST",
                f"https://api.github.com/repos/{repository}/issues/{issue['number']}/comments",
                {"body": comment},
            )
            if status not in (200, 201):
                die(f"could not comment on #{issue['number']}: {status} {created}")
            time.sleep(0.4)

    announcement = next((post for post in filed if post["key"] == ANNOUNCEMENT_KEY), None)
    if announcement is None:
        die(f"missing {ANNOUNCEMENT_KEY}")
    node = have[ANNOUNCEMENT_KEY]
    discussion_id = node.get("id")
    if not discussion_id:
        die("announcement has no node id to pin")
    status, pin_body = gh.request(
        "POST",
        "https://api.github.com/graphql",
        {
            "query": "mutation($id:ID!){ pinDiscussion(input:{discussionId:$id}){ discussion { number } } }",
            "variables": {"id": discussion_id},
        },
    )
    if status == 200 and isinstance(pin_body, dict) and not pin_body.get("errors"):
        print(f"pinned discussion #{announcement['number']}")
    else:
        print(f"discussion pin skipped: {status} {pin_body}", file=sys.stderr)

    write_index(gh)
    Path("review-discussions-filed.json").write_text(
        json.dumps({"discussions": filed}, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"filed {len(filed)} discussions")


if __name__ == "__main__":
    main()
