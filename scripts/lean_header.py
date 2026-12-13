#!/usr/bin/env python3
"""Check that every .lean file begins with the Frohman copyright and Apache-2.0 header.

The first three lines of every .lean file (outside .lake and .git) must be exactly:

    /-
    Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.

Usage: python3 scripts/lean_header.py --check [ROOT]
"""
import sys
from pathlib import Path

EXPECTED = [
    "/-",
    "Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.",
    "Released under Apache 2.0 license as described in the file LICENSE.",
]


def main() -> int:
    args = [a for a in sys.argv[1:] if a != "--check"]
    root = Path(args[0] if args else ".")
    bad = ok = 0
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts or ".git" in path.parts:
            continue
        head = path.read_text(encoding="utf-8").splitlines()[:3]
        if head != EXPECTED:
            print(f"header drift: {path.relative_to(root)}")
            bad += 1
        else:
            ok += 1
    print(f"{root.resolve().name}: {bad} drifted, {ok} ok")
    if ok == 0:
        print("no .lean files found")
        return 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
