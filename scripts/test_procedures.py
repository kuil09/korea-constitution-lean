#!/usr/bin/env python3
"""Boundary, provenance, input-domain, and cross-runtime checks for procedures."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

from gen_procedure_bridge import OUTPUT, render
from gen_text import parse
from procedure_cli import CATALOG_PATH, MAX_SAFE_INTEGER, ROOT, evaluate, load_catalog, validate_catalog


# Expected outcomes are specified independently from the shared threshold JSON.
# In particular, 150/300 is not a majority; 200/300 is two-thirds inclusive.
BOUNDARIES = [
    ("assembly-general", {"seated": 300, "present": 151, "yes": 76}, "threshold_met"),
    ("assembly-general", {"seated": 300, "present": 150, "yes": 150}, "threshold_not_met"),
    ("assembly-general", {"seated": 300, "present": 151, "yes": 75}, "threshold_not_met"),
    ("assembly-general", {"seated": 300, "present": 200, "yes": 100}, "threshold_not_met"),
    ("assembly-general", {"seated": 300, "present": 200, "yes": 101}, "threshold_met"),
    ("assembly-general", {"seated": 299, "present": 150, "yes": 76}, "threshold_met"),
    ("bill-reconsideration", {"seated": 300, "present": 151, "yes": 101}, "threshold_met"),
    ("bill-reconsideration", {"seated": 300, "present": 151, "yes": 100}, "threshold_not_met"),
    ("bill-reconsideration", {"seated": 300, "present": 150, "yes": 150}, "threshold_not_met"),
    ("bill-reconsideration", {"seated": 299, "present": 150, "yes": 100}, "threshold_met"),
    ("bill-reconsideration", {"seated": 300, "present": 200, "yes": 133}, "threshold_not_met"),
    ("bill-reconsideration", {"seated": 300, "present": 200, "yes": 134}, "threshold_met"),
    ("impeachment-president", {"seated": 300, "present": 300, "yes": 200, "sponsors": 151}, "threshold_met"),
    ("impeachment-president", {"seated": 300, "present": 300, "yes": 199, "sponsors": 151}, "threshold_not_met"),
    ("impeachment-president", {"seated": 300, "present": 300, "yes": 200, "sponsors": 150}, "threshold_not_met"),
    ("impeachment-president", {"seated": 299, "present": 299, "yes": 200, "sponsors": 150}, "threshold_met"),
    ("impeachment-president", {"seated": 299, "present": 299, "yes": 199, "sponsors": 150}, "threshold_not_met"),
    ("impeachment-president", {"seated": 299, "present": 299, "yes": 200, "sponsors": 149}, "threshold_not_met"),
    ("impeachment-other", {"seated": 300, "present": 300, "yes": 151, "sponsors": 100}, "threshold_met"),
    ("impeachment-other", {"seated": 300, "present": 300, "yes": 150, "sponsors": 100}, "threshold_not_met"),
    ("impeachment-other", {"seated": 300, "present": 300, "yes": 151, "sponsors": 99}, "threshold_not_met"),
    ("impeachment-other", {"seated": 299, "present": 299, "yes": 150, "sponsors": 100}, "threshold_met"),
    ("martial-law-lift", {"seated": 300, "present": 151, "yes": 151}, "threshold_met"),
    ("martial-law-lift", {"seated": 300, "present": 300, "yes": 150}, "threshold_not_met"),
    ("martial-law-lift", {"seated": 299, "present": 150, "yes": 150}, "threshold_met"),
    ("martial-law-lift", {"seated": 299, "present": 299, "yes": 149}, "threshold_not_met"),
    ("martial-law-lift", {"seated": 300, "present": 200, "yes": 101}, "threshold_not_met"),
    ("court-six-votes", {"seated": 9, "present": 9, "yes": 6}, "threshold_met"),
    ("court-six-votes", {"seated": 9, "present": 9, "yes": 5}, "threshold_not_met"),
    ("court-six-votes", {"seated": 6, "present": 6, "yes": 6}, "threshold_met"),
    ("court-six-votes", {"seated": 5, "present": 5, "yes": 5}, "threshold_not_met"),
    ("amendment-assembly", {"seated": 300, "present": 300, "yes": 200}, "threshold_met"),
    ("amendment-assembly", {"seated": 300, "present": 300, "yes": 199}, "threshold_not_met"),
    ("amendment-assembly", {"seated": 300, "present": 151, "yes": 101}, "threshold_not_met"),
    ("amendment-assembly", {"seated": 299, "present": 299, "yes": 200}, "threshold_met"),
    ("amendment-assembly", {"seated": 299, "present": 299, "yes": 199}, "threshold_not_met"),
    ("amendment-referendum", {"eligible": 100, "turnout": 51, "yes": 26}, "threshold_met"),
    ("amendment-referendum", {"eligible": 100, "turnout": 50, "yes": 26}, "threshold_not_met"),
    ("amendment-referendum", {"eligible": 100, "turnout": 51, "yes": 25}, "threshold_not_met"),
    ("amendment-referendum", {"eligible": 99, "turnout": 50, "yes": 26}, "threshold_met"),
    ("amendment-referendum", {"eligible": 99, "turnout": 50, "yes": 25}, "threshold_not_met"),
    ("amendment-referendum", {"eligible": 100, "turnout": 0, "yes": 0}, "threshold_not_met"),
]


class ProceduresTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = load_catalog()

    def check(self, identifier, inputs):
        return evaluate(identifier, inputs, self.catalog)

    def test_boundary_pairs_and_denominators(self):
        for identifier, inputs, expected in BOUNDARIES:
            with self.subTest(identifier=identifier, inputs=inputs):
                result = self.check(identifier, inputs)
                self.assertEqual(result["status"], expected)
                self.assertTrue(result["checks"])
                self.assertEqual(result["issues"], [])

    def test_missing_inputs_are_not_zero_or_success(self):
        for inputs in ({}, {"seated": 300}, {"seated": 300, "present": 151, "yes": None}, {"seated": 300, "present": 151, "yes": ""}):
            result = self.check("assembly-general", inputs)
            self.assertEqual(result["status"], "insufficient_input")
            self.assertEqual(result["checks"], [])

    def test_reject_fraction_boolean_string_nonfinite_and_unsafe_integer(self):
        for bad in (-1, 0.5, True, False, "76", [], {}, float("nan"), float("inf"), float("-inf"), MAX_SAFE_INTEGER + 1):
            with self.subTest(bad=bad):
                result = self.check("assembly-general", {"seated": 300, "present": 151, "yes": bad})
                self.assertEqual(result["status"], "invalid_input")
                self.assertEqual(result["checks"], [])
                # Invalid floats are not leaked into otherwise strict JSON output.
                json.dumps(result, allow_nan=False)

    def test_reject_impossible_counts_and_unknown_fields(self):
        cases = [
            ("assembly-general", {"seated": 0, "present": 0, "yes": 0}),
            ("assembly-general", {"seated": 300, "present": 301, "yes": 200}),
            ("assembly-general", {"seated": 300, "present": 151, "yes": 152}),
            ("impeachment-president", {"seated": 300, "present": 300, "yes": 200, "sponsors": 301}),
            ("court-six-votes", {"seated": 10, "present": 10, "yes": 6}),
            ("court-six-votes", {"seated": 9, "present": 5, "yes": 6}),
            ("amendment-referendum", {"eligible": 100, "turnout": 101, "yes": 60}),
            ("amendment-referendum", {"eligible": 0, "turnout": 0, "yes": 0}),
            ("assembly-general", {"seated": 300, "present": 151, "yes": 76, "no": 75}),
        ]
        for identifier, inputs in cases:
            result = self.check(identifier, inputs)
            self.assertEqual(result["status"], "invalid_input", (identifier, inputs))
            self.assertEqual(result["checks"], [])

    def test_invalid_beats_missing_when_both_occur(self):
        result = self.check("assembly-general", {"seated": -300})
        self.assertEqual(result["status"], "invalid_input")
        self.assertEqual({i["code"] for i in result["issues"]}, {"invalid_integer", "missing_field"})

    def test_unknown_procedure_and_nonobjects_fail_closed(self):
        self.assertEqual(self.check("not-a-procedure", {})["status"], "invalid_input")
        for inputs in (None, [], 3, "", True):
            result = self.check("assembly-general", inputs)
            self.assertEqual(result["status"], "invalid_input")
            self.assertEqual(result["checks"], [])

    def test_arithmetic_remains_exact_at_javascript_safe_integer_limit(self):
        n = MAX_SAFE_INTEGER
        result = self.check("amendment-assembly", {"seated": n, "present": n, "yes": 6004799503160661})
        self.assertEqual(result["status"], "threshold_met")
        self.assertEqual(result["checks"][0]["minimum"], 6004799503160661)
        self.assertEqual(self.check("amendment-assembly", {"seated": n, "present": n, "yes": 6004799503160660})["status"], "threshold_not_met")

    def test_claim_scope_survives_all_results(self):
        for identifier, inputs, _ in BOUNDARIES:
            result = self.check(identifier, inputs)
            self.assertIs(result["verification"]["runtimeProof"], False)
            self.assertIsNone(result["legalConclusion"])
            self.assertTrue(result["sourceRefs"])
            self.assertTrue(result["assumptions"])
            self.assertTrue(result["exclusions"])
            self.assertTrue(result["leanLinks"])
        six = self.check("court-six-votes", {"seated": 6, "present": 6, "yes": 6})
        self.assertTrue(any("별도 정족수" in s for s in six["exclusions"]))
        self.assertIn("6인 찬성 요건", six["message"])

    def test_source_quotes_and_declaration_anchors_are_real(self):
        articles = {(a["part"], a["num"]): a for a in parse()[4]}
        self.assertEqual(self.catalog["source"]["effectiveFrom"], "1988-02-25")
        for p in self.catalog["procedures"]:
            for ref in p["sourceRefs"]:
                a = articles["main", ref["article"]]
                paragraph = next(x for x in a["paras"] if x["num"] == ref["paragraph"])
                self.assertEqual(ref["quote"], paragraph["text"])
                self.assertEqual(ref["articleId"], f'main-{ref["article"]}')
            for link in p["leanLinks"]:
                path = ROOT / link["path"]
                lines = path.read_text(encoding="utf-8").splitlines()
                leaf = link["declaration"].rsplit(".", 1)[1]
                self.assertRegex(lines[link["line"] - 1], r"^theorem " + re.escape(leaf) + r"\b")
                self.assertIn("namespace " + link["declaration"].rsplit(".", 1)[0], "\n".join(lines))

    def test_generated_bridge_is_fresh_and_uses_catalog_numbers(self):
        source_hash = hashlib.sha256(CATALOG_PATH.read_bytes()).hexdigest()
        self.assertEqual(OUTPUT.read_text(encoding="utf-8"), render(self.catalog, source_hash))
        changed = copy.deepcopy(self.catalog)
        changed["procedures"][0]["checks"][0]["threshold"]["op"] = "ge"
        alternative = render(changed, "test")
        self.assertIn("(seated ≤ 2 * present)", alternative)
        self.assertNotEqual(alternative, render(self.catalog, "test"))

    def test_broken_catalog_cannot_report_success(self):
        for edit in (
            lambda c: c["verification"].update(runtimeProof=True),
            lambda c: c["procedures"][0].update(checks=[]),
            lambda c: c["procedures"][0]["checks"][0]["threshold"].update(op="maybe"),
            lambda c: c["procedures"][0]["checks"][0]["threshold"].update(denominator=0),
            lambda c: c["procedures"][0].update(sourceRefs=[]),
        ):
            changed = copy.deepcopy(self.catalog)
            edit(changed)
            with self.assertRaises(ValueError):
                validate_catalog(changed)

    def test_python_and_javascript_outputs_match(self):
        node = shutil.which("node")
        self.assertIsNotNone(node, "Node is required for the browser/Python parity gate")
        cases = [{"id": identifier, "inputs": inputs} for identifier, inputs, _ in BOUNDARIES]
        for bad in (-1, 0.5, True, False, "76", [], {}, MAX_SAFE_INTEGER + 1, None, ""):
            cases.append({"id": "assembly-general", "inputs": {"seated": 300, "present": 151, "yes": bad}})
        cases += [
            {"id": "assembly-general", "inputs": {}},
            {"id": "assembly-general", "inputs": {"seated": -300}},
            {"id": "assembly-general", "inputs": {"seated": 300.0, "present": 151.0, "yes": 76.0}},
            {"id": "unknown", "inputs": {}},
            {"id": "assembly-general", "inputs": []},
            {"id": "amendment-assembly", "inputs": {"seated": MAX_SAFE_INTEGER, "present": MAX_SAFE_INTEGER, "yes": 6004799503160661}},
            {"id": "amendment-assembly", "inputs": {"seated": MAX_SAFE_INTEGER, "present": MAX_SAFE_INTEGER, "yes": 6004799503160660}},
        ]
        code = """
const fs = require('fs');
const api = require('./web/procedures.js');
const catalog = JSON.parse(fs.readFileSync('source/procedures.json', 'utf8'));
const engine = api.create(catalog);
const cases = JSON.parse(fs.readFileSync(0, 'utf8'));
const results = cases.map(c => engine.evaluate(c.id, c.inputs));
const rejected = [NaN, Infinity, -Infinity].map(value => engine.evaluate('assembly-general', {seated:300,present:151,yes:value}));
const list = engine.list(); list[0].checks.length = 0;
const stillValid = engine.evaluate('assembly-general', {seated:300,present:151,yes:76});
let invalidCatalogRejected = false;
catalog.procedures[0].checks = [];
try { api.create(catalog); } catch (_) { invalidCatalogRejected = true; }
process.stdout.write(JSON.stringify({results, rejected, stillValid, invalidCatalogRejected}));
"""
        completed = subprocess.run([node, "-e", code], cwd=ROOT, input=json.dumps(cases), text=True, capture_output=True, check=True)
        browser = json.loads(completed.stdout)
        expected = [self.check(c["id"], c["inputs"]) for c in cases]
        self.assertEqual(browser["results"], expected)
        self.assertTrue(all(x["status"] == "invalid_input" and not x["checks"] for x in browser["rejected"]))
        self.assertEqual(browser["stillValid"]["status"], "threshold_met")
        self.assertTrue(browser["invalidCatalogRejected"])

    def test_cli_stdio_and_error_exit_codes(self):
        command = [sys.executable, str(ROOT / "scripts" / "procedure_cli.py"), "check", "martial-law-lift"]
        good = subprocess.run(command, input='{"seated":299,"present":150,"yes":150}', text=True, capture_output=True)
        self.assertEqual(good.returncode, 0)
        self.assertEqual(json.loads(good.stdout)["status"], "threshold_met")
        unmet = subprocess.run(command, input='{"seated":300,"present":150,"yes":150}', text=True, capture_output=True)
        self.assertEqual(unmet.returncode, 0)
        self.assertEqual(json.loads(unmet.stdout)["status"], "threshold_not_met")
        for raw in ('{}', '{"seated":300,"seated":299,"present":150,"yes":150}', 'NaN', 'not-json'):
            invalid = subprocess.run(command, input=raw, text=True, capture_output=True)
            self.assertEqual(invalid.returncode, 2)
            self.assertIn(json.loads(invalid.stdout)["status"], ("invalid_input", "insufficient_input"))


if __name__ == "__main__":
    unittest.main()
