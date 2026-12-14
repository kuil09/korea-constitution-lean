#!/usr/bin/env python3
"""Deterministic identity for the source tree used by a completed check.

Hash scheme ``korea-constitution-source-v1`` includes relative UTF-8 path names
and exact file bytes, each length-prefixed with an unsigned 8-byte big-endian
length, in path order. The scheme name followed by NUL prefixes the stream.
It covers Lean, legal source data, scripts, web, docs, workflows, and root source
or configuration files. Build output, dependency directories and caches do not
participate. A timestamp, file owner, or platform-specific executable bit cannot
change the content identity. Symlinks in the selected source are rejected.

This checksum ties a local build report to source content; it is not a signature
or an independent assertion that a legal interpretation is correct.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "korea-constitution-source-v1"
SOURCE_DIRECTORIES = frozenset({"KoreaConstitution", "source", "scripts", "web", "docs", ".github"})
IGNORED_DIRECTORIES = frozenset({".git", ".lake", "site", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", ".cache", "node_modules", ".venv", "venv"})
IGNORED_SUFFIXES = frozenset({".pyc", ".pyo", ".olean", ".ilean", ".ir"})
ROOT_SUFFIXES = frozenset({".lean", ".toml", ".json", ".md", ".yaml", ".yml", ".txt", ".lock"})
ROOT_NAMES = frozenset({".gitignore", ".gitattributes", "lean-toolchain", "Makefile", "Justfile", "Dockerfile", "LICENSE", "COPYING"})
DIGEST_RE = re.compile(r"[0-9a-f]{64}")
COMMIT_RE = re.compile(r"[0-9a-f]{40}")
TRAILER_RE = re.compile(
    r"SOURCE_FINGERPRINT_SCHEMA=(?P<schema>[^\n]+)\n"
    r"SOURCE_TREE_SHA256_BEFORE=(?P<before>[0-9a-f]{64})\n"
    r"SOURCE_TREE_SHA256_AFTER=(?P<after>[0-9a-f]{64})\n"
    r"SOURCE_COMMIT=(?P<commit>[0-9a-f]{40})\n"
    r"CHECK_COMPLETED=success\n?\Z"
)


def is_source_path(path: Path | str) -> bool:
    """Select source paths without requiring the path to exist (covers deletes)."""
    path = Path(path)
    if path.is_absolute() or not path.parts or ".." in path.parts:
        return False
    if any(part in IGNORED_DIRECTORIES for part in path.parts) or path.name == ".DS_Store" or path.suffix in IGNORED_SUFFIXES:
        return False
    if len(path.parts) > 1:
        return path.parts[0] in SOURCE_DIRECTORIES
    return path.name in ROOT_NAMES or path.suffix.lower() in ROOT_SUFFIXES or path.name.startswith("LICENSE.")


def source_files(root: Path = ROOT) -> list[Path]:
    root = Path(root)
    paths = []
    for candidate in root.iterdir():
        if candidate.name in SOURCE_DIRECTORIES:
            if candidate.is_symlink():
                raise ValueError("Source directory must not be a symlink: " + candidate.name)
            if not candidate.is_dir():
                raise ValueError("Expected a source directory: " + candidate.name)
            for directory, dirs, files in os.walk(candidate, followlinks=False):
                dirs[:] = sorted(name for name in dirs if name not in IGNORED_DIRECTORIES)
                for name in dirs:
                    child = Path(directory) / name
                    if child.is_symlink():
                        raise ValueError("Source directory must not be a symlink: " + str(child.relative_to(root)))
                for name in sorted(files):
                    child = Path(directory) / name
                    if is_source_path(child.relative_to(root)):
                        if child.is_symlink() or not child.is_file():
                            raise ValueError("Source must be a regular file: " + str(child.relative_to(root)))
                        paths.append(child)
        elif is_source_path(candidate.relative_to(root)):
            if candidate.is_symlink() or not candidate.is_file():
                raise ValueError("Root source must be a regular file: " + candidate.name)
            paths.append(candidate)
    return sorted(paths, key=lambda path: path.relative_to(root).as_posix())


def source_fingerprint(root: Path = ROOT) -> str:
    root = Path(root)
    digest = hashlib.sha256((SCHEMA + "\0").encode("ascii"))
    for path in source_files(root):
        name = path.relative_to(root).as_posix().encode("utf-8")
        content = path.read_bytes()
        digest.update(len(name).to_bytes(8, "big"))
        digest.update(name)
        digest.update(len(content).to_bytes(8, "big"))
        digest.update(content)
    return digest.hexdigest()


def git_commit(root: Path = ROOT) -> str:
    completed = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, text=True, capture_output=True)
    commit = completed.stdout.strip()
    if completed.returncode or not COMMIT_RE.fullmatch(commit):
        raise ValueError("A source commit is required for a verified build")
    return commit


def source_is_committed(root: Path = ROOT) -> bool:
    """A report's commit links must name the actual checked source contents.

    Comparing selected paths with the index also detects ignored or untracked
    source files, which ``git status`` alone can hide. Comparing to HEAD detects
    both staged and unstaged changes. Non-source previews/caches are irrelevant.
    """
    root = Path(root)
    completed = subprocess.run(["git", "ls-files", "--cached", "-z"], cwd=root, capture_output=True)
    if completed.returncode:
        return False
    tracked = {name.decode("utf-8") for name in completed.stdout.split(b"\0") if name}
    tracked_source = {name for name in tracked if is_source_path(name)}
    current_source = {path.relative_to(root).as_posix() for path in source_files(root)}
    if not current_source or current_source != tracked_source:
        return False
    diff = subprocess.run(
        ["git", "diff", "--quiet", "--no-ext-diff", "--no-textconv", "HEAD", "--", *sorted(current_source)],
        cwd=root, capture_output=True,
    )
    return diff.returncode == 0


def verify_completed_log(log: str, root: Path = ROOT) -> dict:
    """Reject incomplete, stale, changed-during-build, or uncommitted evidence."""
    match = TRAILER_RE.search(log)
    if match is None:
        raise ValueError("Build log has no complete source-identity success trailer; rerun scripts/check.sh")
    if match["schema"] != SCHEMA:
        raise ValueError("Build log uses an unsupported source fingerprint schema")
    if match["before"] != match["after"]:
        raise ValueError("Source changed while the build checks were running")
    current = source_fingerprint(root)
    if match["after"] != current:
        raise ValueError("Build log source fingerprint does not match the current source; rerun scripts/check.sh")
    commit = git_commit(root)
    if match["commit"] != commit:
        raise ValueError("Build log commit does not match the current checkout; rerun scripts/check.sh")
    if not source_is_committed(root):
        raise ValueError("Verified metadata requires committed, unchanged source; use --preview for local edits")
    return {"sourceTreeSha256": current, "sourceFingerprintSchema": SCHEMA, "commit": commit}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", action="store_true", help="Print the fingerprint schema name instead of the digest")
    args = parser.parse_args()
    print(SCHEMA if args.schema else source_fingerprint())


if __name__ == "__main__":
    main()
