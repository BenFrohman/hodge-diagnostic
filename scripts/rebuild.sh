#!/usr/bin/env bash
# One command from a fresh clone: build, check axioms, check for banned keywords.
set -euo pipefail
cd "$(dirname "$0")/.."
echo "commit:    $(git rev-parse HEAD 2>/dev/null || echo unknown)"
echo "toolchain: $(cat lean-toolchain)"
lake build 2>&1 | tee build.log
if grep -E "warning|error" build.log; then echo "[FAIL] build log has warnings or errors" >&2; exit 1; fi
rm -f build.log
for m in HodgeDiagnostic HodgeDiagnostic.Basic HodgeDiagnostic.Extraction HodgeDiagnostic.Toy; do lake env leanchecker "$m"; echo "[OK] leanchecker replayed $m"; done
lake env lean VerifyAxioms.lean | tee /tmp/hd-verify.log
lake env lean PrintAxioms.lean | tee /tmp/hd-print.log
python3 scripts/check_print_axioms.py VerifyAxioms.lean /tmp/hd-verify.log /tmp/hd-print.log
python3 scripts/lean_header.py --check .
bash scripts/check-banned.sh
