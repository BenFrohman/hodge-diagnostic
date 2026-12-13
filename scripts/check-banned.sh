#!/usr/bin/env bash
# Fails if any Lean source contains a forbidden tactic or axiom keyword.
set -euo pipefail
cd "$(dirname "$0")/.."
pat='\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe|partial)[[:space:]]'
if grep -rEn --include='*.lean' --exclude-dir=.lake "$pat" .; then
  echo "[FAIL] forbidden keyword found" >&2
  exit 1
fi
echo "[PASS] no sorry / admit / native_decide / axiom declarations in any .lean file"
