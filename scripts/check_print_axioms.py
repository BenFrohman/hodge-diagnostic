#!/usr/bin/env python3
"""Cross-check `PrintAxioms.lean` (built-in `#print axioms`) against `VerifyAxioms.lean`.

Usage: check_print_axioms.py VerifyAxioms.lean verify-axioms.log print-axioms.log

* The explicit targets are parsed from the three target lists in `VerifyAxioms.lean`.
* The `#print axioms` output must cover exactly that set of theorems (no more, no fewer),
  with no error, warning, `sorryAx` or unknown-constant line.
* Every printed axiom set must be a subset of {propext, Classical.choice, Quot.sound}.
* Every printed axiom set must equal the axiom set that `VerifyAxioms.lean` reported
  for the same declaration.

Nothing is hard-coded: adding a target to `VerifyAxioms.lean` without printing it in
`PrintAxioms.lean` (or the reverse) makes this check fail loudly.
"""
import re
import sys
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def explicit_targets(src: str) -> list[str]:
    start = src.index("def constructiveTargets")
    end = src.index("def isPackageDecl")
    return re.findall(r"`(HodgeDiagnostic\.[A-Za-z0-9_.']+)", src[start:end])


def parse_verify(log: str) -> dict[str, set[str]]:
    out = {}
    for m in re.finditer(r"^\[PASS\] (\S+)\s+axioms: \[(.*)\]\s*$", log, re.M):
        out[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    return out


def parse_print(log: str) -> tuple[dict[str, set[str]], list[str]]:
    out, bad = {}, []
    for line in log.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if m:
            out[m.group(1)] = set()
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if m:
            out[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
            continue
        bad.append(line)
    return out, bad


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__)
        return 2
    targets = explicit_targets(Path(sys.argv[1]).read_text(encoding="utf-8"))
    verify = parse_verify(Path(sys.argv[2]).read_text(encoding="utf-8"))
    printed, unexpected = parse_print(Path(sys.argv[3]).read_text(encoding="utf-8"))
    problems = []
    if len(targets) != len(set(targets)):
        problems.append("duplicate explicit targets in VerifyAxioms.lean")
    for line in unexpected:
        problems.append(f"unexpected line in #print axioms output: {line}")
    if re.search(r"sorryAx", Path(sys.argv[3]).read_text(encoding="utf-8")):
        problems.append("sorryAx appears in #print axioms output")
    for n in sorted(set(targets) - set(printed)):
        problems.append(f"explicit VerifyAxioms target not printed by PrintAxioms.lean: {n}")
    for n in sorted(set(printed) - set(targets)):
        problems.append(f"PrintAxioms.lean prints a declaration that is not an explicit VerifyAxioms target: {n}")
    for n, axs in sorted(printed.items()):
        if not axs <= STANDARD:
            problems.append(f"{n}: non-standard axioms {sorted(axs - STANDARD)}")
        if n not in verify:
            problems.append(f"{n}: no [PASS] line in VerifyAxioms output")
        elif verify[n] != axs:
            problems.append(f"{n}: #print axioms {sorted(axs)} != VerifyAxioms {sorted(verify[n])}")
    if problems:
        for p in problems:
            print(f"[FAIL] {p}")
        print("[FAIL] #print axioms cross-check against VerifyAxioms")
        return 1
    print(f"[PASS] #print axioms cross-check: {len(targets)} explicit VerifyAxioms targets, "
          "identical theorem set and identical axiom sets, standard axioms only, no sorryAx")
    return 0


if __name__ == "__main__":
    sys.exit(main())
