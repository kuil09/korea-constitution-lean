#!/usr/bin/env python3
"""Regression checks for citation scope, honest evidence states, and API contracts."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import build_evidence as evidence
import gen_text


class ReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = {(a["part"], a["num"]): a for a in gen_text.parse()[4]}

    def refs(self, text, part="main", number=53, paragraph=6, item=0):
        return evidence.extract_references(text, evidence.address(part, number, paragraph, item), self.index)

    def test_explicit_reference_is_not_double_counted_as_local_paragraph(self):
        rows = self.refs("제65조제2항의 절차", number=53)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["to"], evidence.address("main", 65, 2))
        self.assertEqual(rows[0]["status"], "present")

    def test_same_article_paragraph_and_repeated_occurrences(self):
        rows = self.refs("제4항과 제5항의 규정. 제5항에 의하여")
        self.assertEqual([r["to"]["paragraph"] for r in rows], [4, 5, 5])
        self.assertEqual({r["toArticle"] for r in rows}, {"main-53"})
        self.assertEqual(len({r["id"] for r in rows}), 3)

    def test_unnumbered_paragraph_is_zero_not_one(self):
        rows = self.refs("제49조 및 제49조제1항")
        self.assertEqual([r["status"] for r in rows], ["present", "missing_in_snapshot"])
        self.assertIsNone(rows[0]["to"]["paragraph"])
        rows = self.refs("제89조제16호")
        self.assertEqual(rows[0]["to"], evidence.address("main", 89, 0, 16))
        self.assertEqual(rows[0]["status"], "present")

    def test_range_expansion_checks_interior_targets(self):
        rows = self.refs("제1항부터 제3항까지")
        self.assertEqual([r["to"]["paragraph"] for r in rows], [1, 2, 3])
        self.assertTrue(all(r["quote"] == "제1항부터 제3항까지" for r in rows))
        altered = copy.deepcopy(self.index)
        altered[("main", 53)]["paras"] = [p for p in altered[("main", 53)]["paras"] if p["num"] != 2]
        checked = evidence.extract_references("제1항부터 제3항까지", evidence.address("main", 53, 6, 0), altered)
        self.assertEqual([r["status"] for r in checked], ["present", "missing_in_snapshot", "present"])
        self.assertNotIn("찾지 못했습니다", checked[2]["reason"])

    def test_reverse_or_excessive_range_is_unresolved(self):
        for text in ("제3항부터 제1항까지", "제1조부터 제999999조까지"):
            with self.subTest(text=text):
                rows = self.refs(text)
                self.assertEqual(len(rows), 1)
                self.assertEqual(rows[0]["status"], "unresolved")

    def test_addenda_and_main_have_distinct_scopes(self):
        local = self.refs("제1항", part="addenda", number=4, paragraph=2)
        self.assertEqual(local[0]["to"], evidence.address("addenda", 4, 1))
        explicit = self.refs("제1조. 헌법 제1조. 부칙 제2조.", part="addenda", number=4, paragraph=2)
        self.assertEqual([r["toArticle"] for r in explicit], ["addenda-1", "main-1", "addenda-2"])

    def test_missing_external_and_ambiguous_are_different(self):
        self.assertEqual(self.refs("제131조")[0]["status"], "missing_in_snapshot")
        external = self.refs("민법 제1057조")[0]
        self.assertEqual(external["status"], "out_of_scope")
        self.assertEqual(external["externalLaw"], "민법")
        self.assertIsNone(external["toArticle"])
        self.assertIsNone(external["to"])
        for text in ("동항", "제10조의2"):
            self.assertEqual(self.refs(text)[0]["status"], "unresolved")
        ambiguous = self.refs("민법 제1조에 따라 제2항에서")
        self.assertEqual(ambiguous[1]["status"], "unresolved")

    def test_relative_references_require_an_unambiguous_anchor(self):
        self.assertEqual(self.refs("전항", paragraph=2)[0]["to"], evidence.address("main", 53, 1))
        self.assertEqual(self.refs("전항", number=49, paragraph=0)[0]["status"], "unresolved")
        rows = self.refs("제65조제2항 및 동항")
        self.assertEqual(rows[1]["to"], evidence.address("main", 65, 2))
        self.assertEqual(rows[1]["status"], "present")

    def test_relative_compounds_keep_article_and_paragraph_scope(self):
        for text in ("제53조제1항 및 동조 제2항", "제53조제1항 및 동조제2항"):
            with self.subTest(text=text):
                row = self.refs(text, number=65, paragraph=2)[-1]
                self.assertEqual(row["to"], evidence.address("main", 53, 2))
                self.assertEqual(row["status"], "present")
                self.assertEqual(row["kind"], "relative")
        row = self.refs("제54조제3항 및 동항 제2호", number=65, paragraph=2)[-1]
        self.assertEqual(row["to"], evidence.address("main", 54, 3, 2))
        self.assertEqual(row["status"], "present")
        row = self.refs("부칙 제4조제1항 및 동조 제2항", number=65, paragraph=2)[-1]
        self.assertEqual(row["to"], evidence.address("addenda", 4, 2))
        self.assertEqual(row["status"], "present")

    def test_relative_compounds_do_not_invent_missing_antecedents(self):
        for text in ("동조 제2항", "동항 제1호"):
            with self.subTest(text=text):
                rows = self.refs(text, number=65, paragraph=2)
                self.assertEqual([r["status"] for r in rows], ["unresolved", "unresolved"])
                self.assertIsNone(rows[-1]["to"])
        rows = self.refs("민법 제1조 및 동조 제2항", number=65, paragraph=2)
        self.assertEqual([r["status"] for r in rows], ["out_of_scope"] * 3)
        self.assertIsNone(rows[-1]["toArticle"])
        rows = self.refs("민법 제1조제1항 및 동항 제2호", number=65, paragraph=2)
        self.assertEqual([r["status"] for r in rows], ["out_of_scope"] * 3)

    def test_unicode_offsets_are_codepoints_and_end_exclusive(self):
        text = "문자 😀 제1항의 요건"
        row = self.refs(text)[0]
        span = row["sourceSpan"]
        self.assertEqual(text[span["start"]:span["end"]], row["quote"])
        self.assertEqual(span["start"], 5)
        self.assertEqual(span["unit"], "unicode_codepoints")


class EvidenceContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = evidence.build_catalog({})
        cls.schema = json.loads((evidence.ROOT / "web" / "schema" / "evidence.schema.json").read_text(encoding="utf-8"))

    def test_actual_snapshot_coverage_and_no_invented_cross_article_edges(self):
        coverage = self.catalog["coverage"]
        self.assertEqual((coverage["mainArticles"], coverage["addendaArticles"]), (130, 6))
        self.assertEqual((coverage["paragraphs"], coverage["items"]), (299, 25))
        self.assertEqual(coverage["references"], 22)
        self.assertEqual(coverage["referenceStatuses"], {"present": 22, "missing_in_snapshot": 0, "unresolved": 0, "out_of_scope": 0})
        self.assertEqual(coverage["crossArticleReferences"], 0)
        self.assertFalse(coverage["referenceExtractionComplete"])
        self.assertEqual(coverage["delegationSites"], 101)
        self.assertTrue(all(d["status"] == "external_scope_unmapped" for d in self.catalog["delegations"]))

    def test_source_hash_and_unknown_retrieval_time(self):
        source = self.catalog["source"]
        self.assertEqual(source["textSha256"], hashlib.sha256(gen_text.SRC.read_bytes()).hexdigest())
        self.assertIsNone(source["retrievedAt"])
        self.assertEqual(source["effectiveFrom"], "1988-02-25")
        self.assertEqual(source["promulgatedOn"], "1987-10-29")
        self.assertTrue(source["snapshotOnly"])

    def test_preview_does_not_claim_lean_verification(self):
        self.assertEqual(self.catalog["build"]["verification"], "not_verified")
        self.assertIsNone(self.catalog["build"]["commit"])
        self.assertTrue(all(a["formalization"]["url"] is None for a in self.catalog["articles"]))

    def test_success_requires_commit_and_audit_evidence(self):
        # Synthetic report shape only: its digest must nevertheless identify the
        # real current source. It is not emitted as a published build report.
        stats = {"commit": "a" * 40, "ci": {"build": "success", "axiomAudit": "ok"}, "audit": {"ok": True, "constants": 100},
                 "sourceTreeSha256": evidence.source_fingerprint(evidence.ROOT), "sourceFingerprintSchema": evidence.SOURCE_FINGERPRINT_SCHEMA}
        self.assertEqual(evidence._build_report(stats)["verification"], "verified")
        for change in ({"commit": "main"}, {"commit": None}, {"audit": {"ok": False, "constants": 100}}, {"audit": {"ok": True}}, {"audit": {"ok": True, "constants": True}}, {"ci": {"build": "failure", "axiomAudit": "ok"}},
                       {"sourceTreeSha256": None}, {"sourceTreeSha256": "b" * 64}, {"sourceFingerprintSchema": None}):
            with self.subTest(change=change):
                self.assertEqual(evidence._build_report(dict(stats, **change))["verification"], "not_verified")

    def test_pinned_source_links_never_fall_back_to_mutable_main(self):
        sha = "b" * 40
        digest = evidence.source_fingerprint(evidence.ROOT)
        bound = {"commit": sha, "sourceTreeSha256": digest, "_currentSourceTreeSha256": digest,
                 "sourceFingerprintSchema": evidence.SOURCE_FINGERPRINT_SCHEMA}
        link = evidence._blob_url(bound, "source/constitution.txt", 12)
        self.assertEqual(link, f"https://github.com/kuil09/korea-constitution-lean/blob/{sha}/source/constitution.txt#L12")
        self.assertIsNone(evidence._blob_url({"commit": "main"}, "source/constitution.txt"))
        self.assertIsNone(evidence._blob_url({"commit": sha}, "source/constitution.txt"))
        self.assertIsNone(evidence._blob_url(dict(bound, sourceTreeSha256="a" * 64), "source/constitution.txt"))

    def test_stale_report_does_not_pin_current_text_to_old_commit(self):
        old_report = {"commit": "b" * 40, "sourceTreeSha256": "b" * 64,
                      "sourceFingerprintSchema": evidence.SOURCE_FINGERPRINT_SCHEMA,
                      "ci": {"build": "success", "axiomAudit": "ok"}, "audit": {"ok": True, "constants": 100}}
        catalog = evidence.build_catalog(old_report)
        self.assertEqual(catalog["build"]["verification"], "not_verified")
        self.assertEqual(catalog["build"]["commit"], old_report["commit"])
        self.assertTrue(all(a["sourceFileUrl"] is None and a["formalization"]["url"] is None for a in catalog["articles"]))
        self.assertTrue(all(t["url"] is None for a in catalog["articles"] for t in a["formalization"]["theorems"]))
        self.assertTrue(all(r["sourceUrl"] is None for r in catalog["reviews"]))

    def test_reviews_and_topics_keep_their_evidence_kind(self):
        self.assertTrue(all(r["liveState"] is None and r["provenance"] == "repository_review_note" for r in self.catalog["reviews"]))
        self.assertTrue(all(t["kind"] == "editorial_navigation" for t in self.catalog["topics"]))
        self.assertEqual(len(self.catalog["topics"]), 6)
        notes = {r["key"]: r for r in self.catalog["reviews"]}
        self.assertIn("main-65", notes["int-art65"]["articleIds"])
        self.assertIn("addenda-4", notes["cls-r2-addenda"]["articleIds"])
        self.assertNotIn("main-4", notes["cls-r2-addenda"]["articleIds"])

    def test_source_offsets_fail_on_mismatched_quote(self):
        changed = copy.deepcopy(self.catalog)
        changed["references"][0]["quote"] += "변경"
        with self.assertRaisesRegex(ValueError, "Quote offset mismatch"):
            evidence.validate_catalog(changed)

    def test_source_version_change_requires_explicit_metadata_update(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "constitution.txt"
            path.write_text(gen_text.SRC.read_text(encoding="utf-8").replace("1988. 2. 25.", "2000. 1. 1.", 1), encoding="utf-8")
            with patch.object(gen_text, "SRC", path):
                with self.assertRaisesRegex(ValueError, "Source version changed"):
                    evidence.build_catalog({})

    def test_comment_examples_are_not_indexed_as_theorems(self):
        source = '/- outer\n/- nested -/\ntheorem art1_fake : True := by trivial\n-/\n-- theorem art2_fake : True := by trivial\ndef note := "theorem art3_fake"\ntheorem art4_real : True := by trivial\n'
        lines = evidence._lean_code(source).splitlines()
        found = [(i + 1, m[2]) for i, line in enumerate(lines) if (m := evidence.DECL_RE.match(line)) and m[1] == "theorem"]
        self.assertEqual(found, [(7, "art4_real")])

    def test_api_write_includes_one_bundle_per_article_and_is_deterministic(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            first = evidence.write_catalog({}, out)
            original = (out / "api/v1/constitution.json").read_bytes()
            evidence.write_catalog({}, out)
            self.assertEqual((out / "api/v1/constitution.json").read_bytes(), original)
            self.assertEqual(len(list((out / "api/v1/articles").glob("*.json"))), 136)
            single = json.loads((out / "api/v1/articles/main-65.json").read_text(encoding="utf-8"))
            self.assertEqual(single, evidence.article_bundle(first, "main-65"))
            self.assertEqual(single["source"]["textSha256"], first["source"]["textSha256"])
            self.assertTrue((out / "api/v1/schema.json").is_file())
            self.assertTrue((out / "api/v1/article.schema.json").is_file())
            self.assertTrue((out / "llms.txt").is_file())

    @unittest.skipUnless(importlib.util.find_spec("jsonschema"), "Optional jsonschema package not installed; cross-record validation still runs")
    def test_json_schema_validates_catalog_and_all_bundles(self):
        import jsonschema
        jsonschema.Draft202012Validator.check_schema(self.schema)
        validator = jsonschema.Draft202012Validator(self.schema, format_checker=jsonschema.FormatChecker())
        validator.validate(self.catalog)
        bundle_schema = {"$schema": self.schema["$schema"], "$ref": "#/$defs/articleBundle", "$defs": self.schema["$defs"]}
        bundle_validator = jsonschema.Draft202012Validator(bundle_schema, format_checker=jsonschema.FormatChecker())
        for article in self.catalog["articles"]:
            bundle_validator.validate(evidence.article_bundle(self.catalog, article["id"]))
        invalid = copy.deepcopy(self.catalog)
        invalid["build"]["verification"] = "verified"
        with self.assertRaises(jsonschema.ValidationError):
            validator.validate(invalid)


if __name__ == "__main__":
    unittest.main()
