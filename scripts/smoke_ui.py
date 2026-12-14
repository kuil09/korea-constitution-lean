#!/usr/bin/env python3
"""Exercise the built public UI in Chromium; run after build_site.py.

Install test-only dependencies from scripts/requirements-ui.txt and run
python3 -m playwright install --with-deps chromium.
"""
from __future__ import annotations

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from threading import Thread

from jsonschema import Draft202012Validator
from playwright.sync_api import sync_playwright


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=Path("site"))
    parser.add_argument("--screenshots", type=Path, default=Path(".lake/ui"))
    args = parser.parse_args()
    args.screenshots.mkdir(parents=True, exist_ok=True)
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=str(args.site.resolve())))
    Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_port}/"
    checks = []
    errors = []
    try:
        with sync_playwright() as playwright:
            browser = playwright.chromium.launch(headless=True)
            context = browser.new_context(viewport={"width": 1440, "height": 1050}, permissions=["clipboard-read", "clipboard-write"])
            page = context.new_page()
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.goto(base + "#view=explore&article=main-65", wait_until="networkidle")
            assert not page.locator("#load-error").is_visible()
            assert page.locator(".article-title").inner_text() == "제65조"
            assert page.locator("#topics button").count() == 6
            page.locator("#topics button").first.click()
            assert page.locator(".article-list-item").count() == 3
            page.screenshot(path=str(args.screenshots / "desktop-article.png"), full_page=True)
            checks.append("source-linked article, topic and navigation")

            page.get_by_role("button", name="근거 복사", exact=True).click()
            copied = json.loads(page.evaluate("navigator.clipboard.readText()"))
            schema = json.loads((args.site / "api/v1/schema.json").read_text())
            article_schema = {"$schema": schema["$schema"], "$defs": schema["$defs"], "$ref": "#/$defs/articleBundle"}
            Draft202012Validator(article_schema).validate(copied)
            endpoint = json.loads((args.site / "api/v1/articles/main-65.json").read_text())
            assert copied == endpoint, "Clipboard evidence must equal the documented article API"
            checks.append("clipboard evidence matches schema and static endpoint")

            page.get_by_role("button", name="절차 계산", exact=True).click()
            page.locator("#procedure-list button").filter(has_text="대통령 탄핵소추").click()
            for key, value in {"seated": 300, "sponsors": 151, "present": 300, "yes": 199}.items():
                page.locator("#input-" + key).fill(str(value))
            page.get_by_role("button", name="조건 확인", exact=True).click()
            assert "미충족" in page.locator("#procedure-result h3").inner_text()
            page.locator("#input-yes").fill("200")
            assert "입력값이 바뀌었습니다" in page.locator("#procedure-result").inner_text()
            page.get_by_role("button", name="조건 확인", exact=True).click()
            assert "충족" in page.locator("#procedure-result h3").inner_text()
            assert "미충족" not in page.locator("#procedure-result h3").inner_text()
            page.screenshot(path=str(args.screenshots / "desktop-calculator.png"), full_page=True)
            checks.append("199/200 boundary and stale-result invalidation")

            page.get_by_role("button", name="결과와 근거 복사", exact=True).click()
            result = json.loads(page.evaluate("navigator.clipboard.readText()"))
            assert result["status"] == "threshold_met" and result["verification"]["runtimeProof"] is False
            assert result["source"]["id"] == result["provenance"]["source"]["id"]
            assert result["legalConclusion"] is None and result["assumptions"] and result["exclusions"]
            page.locator("#input-yes").fill("301")
            page.get_by_role("button", name="조건 확인", exact=True).click()
            assert "입력값을 확인해야" in page.locator("#procedure-result").inner_text()
            page.locator("#input-yes").fill("")
            page.get_by_role("button", name="조건 확인", exact=True).click()
            assert "입력값이 부족" in page.locator("#procedure-result").inner_text()
            checks.append("invalid/missing inputs cannot produce a pass")

            page.get_by_role("button", name="조문 탐색", exact=True).click()
            page.get_by_role("button", name="필터 해제", exact=True).click()
            page.locator("#search").fill("부칙 제2조")
            assert page.locator(".article-list-item").count() == 1
            page.locator(".article-list-item").click()
            assert page.locator(".article-title").inner_text() == "부칙 제2조"
            page.locator("#search").fill("zznoresult")
            assert "일치하는 조문" in page.locator("#article-list").inner_text()
            page.get_by_role("button", name="필터 해제", exact=True).click()
            assert page.locator(".article-list-item").count() == 137
            page.get_by_role("button", name="전체 조문 지도", exact=True).click()
            assert page.locator("#chapter-map").is_visible()
            assert page.locator(".article-number").count() == 136
            page.get_by_role("button", name="에이전트", exact=True).click()
            assert page.locator("#agents-view").is_visible()
            checks.append("addenda identity, empty search, reset and full map")

            for name in ("build.html", "docs/product-concept.html", "docs/agent-interface.html", "llms.txt", "api/v1/constitution.json", "api/v1/procedures.json", "api/v1/schema.json"):
                response = context.request.get(base + name)
                assert response.ok, name
            for width in (390, 768):
                page.set_viewport_size({"width": width, "height": 844})
                page.goto(base + "#view=explore&article=main-65", wait_until="networkidle")
                assert page.locator("body").evaluate("(element) => element.scrollWidth") <= width
                page.screenshot(path=str(args.screenshots / f"article-{width}.png"), full_page=True)
                page.get_by_role("button", name="절차 계산", exact=True).click()
                assert page.locator("body").evaluate("(element) => element.scrollWidth") <= width
            checks.append("390/768px layouts without horizontal overflow")
            assert not errors, errors
            browser.close()
    finally:
        server.shutdown()
        server.server_close()
    report = {"passed": checks, "consoleErrors": errors}
    (args.screenshots / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
