#!/usr/bin/env python3
"""A successful old log must never certify new or uncommitted source content."""

from __future__ import annotations

import contextlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import build_evidence
import build_identity as identity
import stats


class SourceIdentityTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        files = {
            "KoreaConstitution/Core.lean": "def value : Nat := 1\n",
            "source/constitution.txt": "법문 테스트\n",
            "source/procedures.json": '{"test":1}\n',
            "scripts/review_backlog.json": '{"issues":[]}\n',
            "scripts/check.sh": "#!/bin/sh\ntrue\n",
            "web/main.js": "const value = 1;\n",
            "docs/contract.md": "# Test contract\n",
            ".github/workflows/ci.yml": "name: Test\n",
            "README.md": "# Source identity test fixture\n",
            "lakefile.toml": 'name = "test"\n',
            "lean-toolchain": "leanprover/lean4:v4.36.0\n",
            ".gitignore": ".lake/\nsite/\n__pycache__/\nsource/ignored.txt\n",
        }
        for path, text in files.items():
            target = self.root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
        self.git("init", "-b", "main")
        self.git("add", ".")
        self.git("-c", "user.name=Source identity test", "-c", "user.email=test@example.invalid", "commit", "-m", "Test source snapshot")

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, text=True, capture_output=True, check=True).stdout.strip()

    def log(self, *, before=None, after=None, commit=None):
        # Unit-test log fixture bound to a real temporary committed tree. It is
        # never used to report a Lean build of the production repository.
        digest = identity.source_fingerprint(self.root)
        return "\n".join([
            "axiom audit ok: 1 constants, only standard axioms",
            "Build completed successfully.",
            "SOURCE_FINGERPRINT_SCHEMA=" + identity.SCHEMA,
            "SOURCE_TREE_SHA256_BEFORE=" + (before or digest),
            "SOURCE_TREE_SHA256_AFTER=" + (after or digest),
            "SOURCE_COMMIT=" + (commit or identity.git_commit(self.root)),
            "CHECK_COMPLETED=success",
            "",
        ])

    def test_fingerprint_is_deterministic_and_path_sensitive(self):
        initial = identity.source_fingerprint(self.root)
        self.assertEqual(initial, identity.source_fingerprint(self.root))
        path = self.root / "source/constitution.txt"
        path.touch()
        self.assertEqual(initial, identity.source_fingerprint(self.root))
        path.rename(path.with_name("constitution-renamed.txt"))
        self.assertNotEqual(initial, identity.source_fingerprint(self.root))

    def test_all_relevant_source_families_change_the_fingerprint(self):
        for relative in ("KoreaConstitution/Core.lean", "source/constitution.txt", "source/procedures.json", "scripts/review_backlog.json", "scripts/check.sh", "web/main.js", "docs/contract.md", ".github/workflows/ci.yml", "README.md", "lakefile.toml", "lean-toolchain", ".gitignore"):
            with self.subTest(path=relative):
                before = identity.source_fingerprint(self.root)
                path = self.root / relative
                path.write_bytes(path.read_bytes() + b"\n")
                self.assertNotEqual(before, identity.source_fingerprint(self.root))

    def test_output_and_cache_writes_do_not_change_the_fingerprint(self):
        before = identity.source_fingerprint(self.root)
        for relative in (".lake/check.log", "site/api/v1/constitution.json", "scripts/__pycache__/stats.pyc", "web/node_modules/pkg/index.js", ".cache/result", "KoreaConstitution/Core.olean"):
            path = self.root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("generated output")
        self.assertEqual(before, identity.source_fingerprint(self.root))

    def test_source_additions_and_deletions_change_the_fingerprint(self):
        before = identity.source_fingerprint(self.root)
        new = self.root / "scripts/new_check.py"
        new.write_text("print('new check')\n")
        self.assertNotEqual(before, identity.source_fingerprint(self.root))
        new.unlink()
        self.assertEqual(before, identity.source_fingerprint(self.root))
        (self.root / "source/procedures.json").unlink()
        self.assertNotEqual(before, identity.source_fingerprint(self.root))

    def test_selected_symlinks_are_rejected(self):
        (self.root / "source/link.txt").symlink_to(self.root / "README.md")
        with self.assertRaisesRegex(ValueError, "regular file"):
            identity.source_fingerprint(self.root)

    def test_matching_complete_log_is_accepted(self):
        result = identity.verify_completed_log(self.log(), self.root)
        self.assertEqual(result["sourceTreeSha256"], identity.source_fingerprint(self.root))
        self.assertEqual(result["commit"], identity.git_commit(self.root))

    def test_old_or_incomplete_log_is_rejected(self):
        complete = self.log()
        for old in ("axiom audit ok: 1 constants\nBuild completed successfully\n", complete.replace("CHECK_COMPLETED=success\n", ""), complete + "FAIL: later check failed\n"):
            with self.subTest(log=old):
                with self.assertRaisesRegex(ValueError, "complete source-identity"):
                    identity.verify_completed_log(old, self.root)

    def test_source_changed_during_build_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "changed while"):
            identity.verify_completed_log(self.log(before="a" * 64), self.root)

    def test_successful_old_log_cannot_certify_changed_source(self):
        old = self.log()
        path = self.root / "source/procedures.json"
        path.write_text('{"test":2}\n')
        with self.assertRaisesRegex(ValueError, "fingerprint does not match"):
            identity.verify_completed_log(old, self.root)

    def test_commit_change_requires_a_new_check_even_if_source_is_identical(self):
        old = self.log()
        self.git("-c", "user.name=Source identity test", "-c", "user.email=test@example.invalid", "commit", "--allow-empty", "-m", "Another commit")
        with self.assertRaisesRegex(ValueError, "commit does not match"):
            identity.verify_completed_log(old, self.root)

    def test_fresh_digest_of_uncommitted_source_does_not_get_commit_links(self):
        self.assertTrue(identity.source_is_committed(self.root))
        (self.root / "web/main.js").write_text("const value = 2;\n")
        self.assertFalse(identity.source_is_committed(self.root))
        with self.assertRaisesRegex(ValueError, "committed, unchanged source"):
            identity.verify_completed_log(self.log(), self.root)

    def test_ignored_untracked_source_is_not_mistaken_for_committed_source(self):
        (self.root / "source/ignored.txt").write_text("source absent from HEAD")
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertFalse(identity.source_is_committed(self.root))
        with self.assertRaisesRegex(ValueError, "committed, unchanged source"):
            identity.verify_completed_log(self.log(), self.root)

    def test_stats_requires_identity_and_real_audit_success_together(self):
        log_path = self.root / ".lake/check.log"
        log_path.parent.mkdir()
        log_path.write_text(self.log())
        report = stats.parse_log(log_path, root=self.root)
        self.assertTrue(report["ok"])
        self.assertEqual(report["sourceTreeSha256"], identity.source_fingerprint(self.root))
        log_path.write_text(self.log().replace("axiom audit ok: 1 constants, only standard axioms\n", ""))
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            stats.parse_log(log_path, root=self.root)

    def test_missing_old_and_changed_digests_downgrade_evidence_reports(self):
        digest = identity.source_fingerprint(self.root)
        report = {"commit": identity.git_commit(self.root), "ci": {"build": "success", "axiomAudit": "ok"},
                  "audit": {"ok": True, "constants": 1}, "sourceTreeSha256": digest, "sourceFingerprintSchema": identity.SCHEMA}
        with patch.object(build_evidence, "ROOT", self.root):
            self.assertEqual(build_evidence._build_report(report)["verification"], "verified")
            for missing in ({"sourceTreeSha256": None}, {"sourceTreeSha256": "b" * 64}, {"sourceFingerprintSchema": "unknown"}):
                self.assertEqual(build_evidence._build_report(dict(report, **missing))["verification"], "not_verified")
            (self.root / "source/constitution.txt").write_text("changed legal text\n")
            stale = build_evidence._build_report(report)
            self.assertEqual(stale["verification"], "not_verified")
            self.assertFalse(stale["sourceFingerprintMatches"])
            self.assertEqual(stale["sourceTreeSha256"], digest)
            self.assertNotEqual(stale["currentSourceTreeSha256"], digest)


if __name__ == "__main__":
    unittest.main()
