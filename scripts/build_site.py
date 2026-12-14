#!/usr/bin/env python3
"""Build the static site from web/ and docs/*.md.

Numbers are not written into the summary page. index.html loads stats.json
and fills every figure from that file.

Usage:
  python3 scripts/build_site.py --stats site/stats.json --out site
"""

from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import sys
from pathlib import Path

from build_evidence import write_catalog

ROOT = Path(__file__).resolve().parent.parent
WEB = ROOT / "web"
DOCS = ROOT / "docs"


def die(message: str) -> None:
    print(f"build_site.py: {message}", file=sys.stderr)
    raise SystemExit(1)


def slug(title: str) -> str:
    text = title.strip().lower()
    text = re.sub(r"[^\w\s\-가-힣]", "", text, flags=re.UNICODE)
    text = re.sub(r"\s+", "-", text)
    return text


def rewrite_href(href: str, repository: str) -> str:
    if href.startswith(("http://", "https://", "mailto:")):
        return href
    path, _, fragment = href.partition("#")
    frag = f"#{fragment}" if fragment else ""
    if path.startswith("../"):
        rel = path[3:]
        if rel.endswith(".md"):
            rel = rel[:-3] + ".md"
        return f"https://github.com/{repository}/blob/main/{rel}{frag}"
    if path.endswith(".md"):
        name = path[:-3]
        if name == "README":
            name = "index"
        return f"{name}.html{frag}"
    return href


def inline(source: str, repository: str) -> str:
    pieces: list[str] = []
    cursor = 0
    pattern = re.compile(
        r"(`[^`]+`)|(\*\*[^*]+\*\*)|(\[[^\]]+\]\([^)]+\))|(<https?://[^>\s]+>)"
    )
    for match in pattern.finditer(source):
        pieces.append(html.escape(source[cursor:match.start()]))
        token = match.group(0)
        if token.startswith("`"):
            pieces.append(f"<code>{html.escape(token[1:-1])}</code>")
        elif token.startswith("**"):
            pieces.append(f"<strong>{inline(token[2:-2], repository)}</strong>")
        elif token.startswith("<http"):
            url = token[1:-1]
            pieces.append(f'<a href="{html.escape(url, quote=True)}">{html.escape(url)}</a>')
        else:
            label, href = token[1:-1].split("](", 1)
            href = rewrite_href(href.strip(), repository)
            pieces.append(
                f'<a href="{html.escape(href, quote=True)}">{inline(label, repository)}</a>'
            )
        cursor = match.end()
    pieces.append(html.escape(source[cursor:]))
    return "".join(pieces)


def render_table(rows: list[str], repository: str) -> str:
    parsed = []
    for row in rows:
        cells = [cell.strip() for cell in row.strip().strip("|").split("|")]
        if all(re.fullmatch(r":?-{3,}:?", cell) for cell in cells):
            continue
        parsed.append(cells)
    if not parsed:
        return ""
    head, body = parsed[0], parsed[1:]
    thead = "".join(f"<th>{inline(cell, repository)}</th>" for cell in head)
    body_html = []
    for row in body:
        body_html.append("<tr>" + "".join(f"<td>{inline(cell, repository)}</td>" for cell in row) + "</tr>")
    return "<div class=\"table-wrap\"><table><thead><tr>" + thead + "</tr></thead><tbody>" + "".join(body_html) + "</tbody></table></div>"


def render_markdown(text: str, repository: str) -> str:
    lines = text.splitlines()
    out: list[str] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        if line.startswith("```"):
            lang = line[3:].strip()
            block: list[str] = []
            index += 1
            while index < len(lines) and not lines[index].startswith("```"):
                block.append(lines[index])
                index += 1
            index += 1
            out.append(
                f'<pre><code class="language-{html.escape(lang)}">{html.escape(chr(10).join(block))}</code></pre>'
            )
            continue
        if line.startswith("|"):
            rows = []
            while index < len(lines) and lines[index].startswith("|"):
                rows.append(lines[index])
                index += 1
            out.append(render_table(rows, repository))
            continue
        if line.startswith(">"):
            quoted = []
            while index < len(lines) and lines[index].startswith(">"):
                quoted.append(lines[index][2:] if lines[index].startswith("> ") else lines[index][1:])
                index += 1
            out.append(f"<blockquote><p>{inline(' '.join(part for part in quoted if part.strip()), repository)}</p></blockquote>")
            continue
        heading = re.match(r"^(#{1,6})\s+(.*)$", line)
        if heading:
            level = len(heading.group(1))
            title = heading.group(2).strip()
            out.append(f'<h{level} id="{html.escape(slug(title), quote=True)}">{inline(title, repository)}</h{level}>')
            index += 1
            continue
        if re.match(r"^[-*] ", line):
            items = []
            while index < len(lines) and re.match(r"^[-*] ", lines[index]):
                items.append(lines[index][2:])
                index += 1
            out.append("<ul>" + "".join(f"<li>{inline(item, repository)}</li>" for item in items) + "</ul>")
            continue
        if re.match(r"^\d+\. ", line):
            items = []
            while index < len(lines) and re.match(r"^\d+\. ", lines[index]):
                items.append(re.sub(r"^\d+\.\s+", "", lines[index]))
                index += 1
            out.append("<ol>" + "".join(f"<li>{inline(item, repository)}</li>" for item in items) + "</ol>")
            continue
        if not line.strip():
            index += 1
            continue
        paragraph = [line]
        index += 1
        while index < len(lines) and lines[index].strip() and not lines[index].startswith(("#", ">", "|", "```", "-")) and not re.match(r"^\d+\. ", lines[index]):
            paragraph.append(lines[index])
            index += 1
        out.append("<p>" + inline(" ".join(paragraph), repository) + "</p>")
    return "\n".join(out)


def page_shell(title: str, body: str, depth: int) -> str:
    prefix = "../" * depth
    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{html.escape(title)}</title>
  <link rel="stylesheet" href="{prefix}style.css">
</head>
<body>
  <a class="skip" href="#content">본문으로</a>
  <header class="top">
    <p class="mark"><a href="{prefix}index.html">대한민국헌법 Lean</a></p>
  </header>
  <main id="content" class="doc">
{body}
  </main>
</body>
</html>
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Build the static summary site.")
    parser.add_argument("--stats", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if not args.stats.is_file():
        die(f"missing {args.stats}")
    stats = json.loads(args.stats.read_text(encoding="utf-8"))
    repository = stats.get("repository") or ""
    if not repository:
        die("stats.json has no repository")
    for key in ("articles", "declarations", "generated", "audit", "ci", "commit", "builtAt", "leanVersion"):
        if key not in stats:
            die(f"stats.json is missing {key}")

    out = args.out
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    for name in ("index.html", "style.css", "main.js", "build.html", "stats.js", "procedures.js"):
        source = WEB / name
        if not source.is_file():
            die(f"missing {source}")
        shutil.copyfile(source, out / name)
    (out / "stats.json").write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (out / ".nojekyll").write_text("", encoding="utf-8")

    docs_out = out / "docs"
    docs_out.mkdir()
    for path in sorted(DOCS.glob("*.md")):
        markdown = path.read_text(encoding="utf-8")
        title_match = re.search(r"(?m)^#\s+(.+)$", markdown)
        title = title_match.group(1).strip() if title_match else path.stem
        body = render_markdown(markdown, repository)
        name = "index.html" if path.name == "README.md" else path.stem + ".html"
        (docs_out / name).write_text(page_shell(title, body, 1), encoding="utf-8")
    write_catalog(stats, out)
    shutil.copyfile(ROOT / "source" / "procedures.json", out / "api" / "v1" / "procedures.json")
    print(f"wrote {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
