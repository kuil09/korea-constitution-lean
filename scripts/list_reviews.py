#!/usr/bin/env python3
"""List `-- REVIEW: #n` tags in Lean sources.

The tag ties a declaration to a GitHub issue that records a legal judgment.
This script prints the tags and exits 0 when every tag has an issue number.
A tag with no number is a mistake and fails the check. Missing tags do not
fail the check: the list is the report, and new assumptions are filed as
issues before the tag is added.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "KoreaConstitution"
TAG_RE = re.compile(r"--\s*REVIEW:\s*(#(\d+)|(\S+))?")
DECL_RE = re.compile(
    r"^(?:theorem|example|def|abbrev|structure|inductive|opaque)\s+(\S+)"
)


def main() -> None:
    malformed: list[str] = []
    rows: list[tuple[str, int, str, str]] = []
    for path in sorted(LEAN.rglob("*.lean")):
        lines = path.read_text(encoding="utf-8").splitlines()
        rel = str(path.relative_to(ROOT))
        for index, line in enumerate(lines):
            if "REVIEW:" not in line:
                continue
            match = TAG_RE.search(line)
            if match is None or not match.group(2):
                malformed.append(f"{rel}:{index + 1}: {line.strip()}")
                continue
            number = match.group(2)
            decl = ""
            for later_index, later in enumerate(lines[index : index + 8]):
                stripped = later.strip()
                if later_index == 0:
                    stripped = stripped.split("--", 1)[0].strip()
                if not stripped or stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("-/"):
                    continue
                found = DECL_RE.match(stripped)
                decl = found.group(1) if found else stripped[:80]
                break
            rows.append((rel, index + 1, number, decl))

    print(f"REVIEW tags: {len(rows)}")
    for rel, line, number, decl in rows:
        suffix = f"  {decl}" if decl else ""
        print(f"  #{number}  {rel}:{line}{suffix}")
    if malformed:
        print("MALFORMED REVIEW tags (expected `-- REVIEW: #n`):", file=sys.stderr)
        for item in malformed:
            print(f"  {item}", file=sys.stderr)
        raise SystemExit(1)
    if not rows:
        print("no REVIEW tags yet")


if __name__ == "__main__":
    main()
