#!/usr/bin/env bash
# Build everything and reject banned constructs. Exit code 0 means the tree is clean.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0
mkdir -p .lake
# A failed or interrupted new check must not leave an old success certificate.
: > .lake/check.log
source_before=$(python3 scripts/build_identity.py) || exit 1
source_schema=$(python3 scripts/build_identity.py --schema) || exit 1
source_commit_before=$(git rev-parse HEAD) || exit 1

echo "== 1. generated text layer is up to date"
python3 scripts/gen_text.py --check || fail=1
python3 scripts/gen_procedure_bridge.py --check || fail=1

echo "== 2. banned tokens in .lean sources"
# Audit.lean names sorryAx/ofReduceBool in its own docs, so it is skipped here; it is the kernel-level check itself.
banned='\bsorry\b|\badmit\b|native_decide|\+native|^\s*(@\[[^]]*\]\s*)?((private|protected|noncomputable)\s+)*axiom\b|implemented_by|@\[extern|\bunsafe\b|debug\.skipKernelTC|ofReduceBool|sorryAx'
if grep -rnP "$banned" KoreaConstitution --include='*.lean' | grep -v '^KoreaConstitution/Audit.lean:'; then
  echo "FAIL: banned token found (see lines above)"; fail=1
fi

echo "== 3. opaque only in Core/OpenTexture.lean"
if grep -rnP '^\s*((private|protected|noncomputable)\s+)*opaque\b' KoreaConstitution --include='*.lean' | grep -v '^KoreaConstitution/Core/OpenTexture.lean:'; then
  echo "FAIL: opaque outside Core/OpenTexture.lean"; fail=1
fi

echo "== 4. every chapter file is imported by Audit.lean"
for f in KoreaConstitution/Chapters/*.lean; do
  m="KoreaConstitution.Chapters.$(basename "$f" .lean)"
  grep -q "^import $m$" KoreaConstitution/Audit.lean || { echo "FAIL: $m not imported in Audit.lean"; fail=1; }
done

echo "== 5. lake build (includes the kernel axiom audit)"
lake build 2>&1 | tee .lake/check.log | grep -E '^(error|warning)' -A6
lake_pipeline_status=("${PIPESTATUS[@]}")
if [ "${lake_pipeline_status[0]}" -ne 0 ] || [ "${lake_pipeline_status[1]}" -ne 0 ]; then echo "FAIL: lake build or log capture failed"; fail=1; fi
if ! grep -q "Build completed successfully" .lake/check.log; then echo "FAIL: build failed"; fail=1; fi
if ! grep -q "axiom audit ok" .lake/check.log; then echo "FAIL: axiom audit did not report ok"; fail=1; fi
if grep -q "declaration uses" .lake/check.log; then echo "FAIL: a declaration uses sorry"; fail=1; fi

echo "== 6. REVIEW tags (list only; a tag without an issue number fails)"
python3 scripts/list_reviews.py || fail=1

if [ "$fail" -ne 0 ]; then echo "CHECK FAILED"; exit 1; fi
source_after=$(python3 scripts/build_identity.py) || exit 1
source_commit_after=$(git rev-parse HEAD) || exit 1
if [ "$source_before" != "$source_after" ] || [ "$source_commit_before" != "$source_commit_after" ]; then
  echo "CHECK FAILED: source or commit changed during checks"; exit 1
fi
# Append only after every gate passed. stats.py requires this complete trailer.
printf '%s\n' \
  "SOURCE_FINGERPRINT_SCHEMA=$source_schema" \
  "SOURCE_TREE_SHA256_BEFORE=$source_before" \
  "SOURCE_TREE_SHA256_AFTER=$source_after" \
  "SOURCE_COMMIT=$source_commit_after" \
  "CHECK_COMPLETED=success" >> .lake/check.log || exit 1
grep "axiom audit ok" .lake/check.log | tail -1
echo "CHECK OK"
