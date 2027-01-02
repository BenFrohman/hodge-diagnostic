# hodge-diagnostic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23627612.svg)](https://doi.org/10.5281/zenodo.23627612)

[![ci](https://github.com/BenFrohman/hodge-diagnostic/actions/workflows/ci.yml/badge.svg)](https://github.com/BenFrohman/hodge-diagnostic/actions/workflows/ci.yml)
[![Lean header](https://github.com/BenFrohman/hodge-diagnostic/actions/workflows/lean-header.yml/badge.svg)](https://github.com/BenFrohman/hodge-diagnostic/actions/workflows/lean-header.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.34.1-blueviolet.svg)](lean-toolchain)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25224146-blue.svg)](https://doi.org/10.5281/zenodo.25224146)

Zero-dependency Lean 4 core package. It records, and proves, the exact type-theoretic difference between the two shapes of a rational Hodge counterexample: the `Prop`-valued existential `RationalCounterexample` and the `Type`-valued triple `CE`.

Diagnostic Lean 4 schema: no term of `RationalCounterexample` or `CE` is supplied for any concrete variety. The sorts `Fourfold`, `HodgeClass`, `Cycle` and the map `cl` are schematic parameters.

Author: Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

AI-assistance disclosure: this repository was prepared with AI assistance from Grok. Benjamin Stanley Frohman is the sole author. Grok is not an author or co-author.

## Where the names come from

* `RationalCounterexample : Prop := ∃ D γ, ∀ z, cl D z = γ → False`, and `RationalHodge`, `RationalHodgeNegation`: the names and statements of `Disproof/Type.lean` in [hodge-counterexample-type-lean](https://github.com/BenFrohman/hodge-counterexample-type-lean), the repository of Zenodo record [10.5281/zenodo.23627612](https://doi.org/10.5281/zenodo.23627612) ("The Type of a Rational Hodge Counterexample").
* `CE`: the ledger name, in [hodge-counterexample-audit-schema](https://github.com/BenFrohman/hodge-counterexample-audit-schema) (`docs/LEDGER_TERM.md`, `docs/TO_NEG.md`), for the triple `⟨D_bad, γ_bad, miss⟩`. Here it is the `structure CE` with fields `D`, `γ`, `miss`.

## What is proved (all in `HodgeDiagnostic/`)

Sorts: `RationalCounterexample cl : Prop`, `CE cl : Type`.

| Theorem | Content | Axioms |
|---|---|---|
| `rationalCounterexample_subsingleton` | any two proofs of the `Prop` form are equal (proof irrelevance) | none |
| `CE.toRationalCounterexample`, `CE.toNegation` | a triple gives the existential statement and the function `RationalHodge → False` | none |
| `nonempty_ce_iff` | `Nonempty (CE cl) ↔ RationalCounterexample cl` | none |
| `rationalCounterexample_iff_nonempty_CE` | `RationalCounterexample cl ↔ Nonempty (CE cl)`, the same equivalence oriented from the `Prop` form; the forward direction eliminates the existential into the `Prop` `Nonempty (CE cl)`, so no choice is needed | none |
| `counterexample_to_negation` | existential statement implies the function form | none |
| `negation_to_counterexample`, `counterexample_iff_negation` | the function form implies the existential statement (the one classical step) | standard |
| `ceOfCounterexample` | classical, noncomputable extraction `RationalCounterexample cl → CE cl` | `Classical.choice` |
| `ceOfCounterexampleComputable` | conditional, choice-free extraction `RationalCounterexample cl → CE cl` under the explicit hypotheses `[Encodable (Σ D : Fourfold, HodgeClass D)]` and `[DecidablePred (fun s => ∀ z : Cycle s.1, cl s.1 z = s.2 → False)]` (the first enumerated counterexample, via `Encodable.choose`); `Encodable` is a minimal class defined in this repository, not Mathlib's; produces no counterexample | none |
| `ceOfCounterexampleComputable_spec`, `ceOfCounterexampleComputable_irrel` | the computable extraction forgets back to the given proof, and does not depend on which proof is given | none |
| `ceOfCounterexampleComputable_eq_of_subsingleton` | under `[Subsingleton (CE cl)]` the computable extraction equals `ceOfCounterexample` (the statement mentions `ceOfCounterexample`) | `Classical.choice` |
| `em_of_nonempty_extraction` | Diaconescu: a uniform `∀ α : Type, Nonempty α → α` gives `p ∨ ¬p` | `propext`, `Quot.sound` |
| `ce_extraction_implies_em` | a uniform `RationalCounterexample cl → CE cl`, for every choice of sorts and `cl`, gives `p ∨ ¬p` | `propext`, `Quot.sound` |
| `Toy.toy_ce_not_subsingleton` vs `Toy.toy_counterexample_subsingleton` | on a toy instance (host sort `Bool`, empty cycle sort) `CE` has two distinct terms while the `Prop` form is a subsingleton | none |
| `CE.toSigma_toCE`, `CESigma.toCE_toSigma` | `CE cl` and the dependent pair `Σ' D, Σ' γ, …` are interchangeable | none |

The diagnostic in one line: a proof of `RationalCounterexample cl` forgets the host and the class, because `Exists` eliminates only into `Prop`. Recovering the triple `CE cl` from it can be done (classically, `ceOfCounterexample`), and uniformly, in general, it needs choice: a uniform extraction already implies excluded middle. It is choice-free under explicit `Encodable` and `DecidablePred` hypotheses (`ceOfCounterexampleComputable`), a conditional extraction that produces no counterexample. The toy instance shows that the data in `CE` is real: two different triples map to the same proof.

The toy instance is a sentinel, not a variety. Nothing here bears on the geometry of the Hodge conjecture. There is no `Semantics.lean` and no paper claim: the statements above are the Lean statements themselves.

## Reproduce

Requires [elan](https://github.com/leanprover/elan). No Mathlib and no other dependency. Lean toolchain: `leanprover/lean4:v4.34.1` (pinned in `lean-toolchain`).

```bash
git clone https://github.com/BenFrohman/hodge-diagnostic && cd hodge-diagnostic && lake build && lake env lean VerifyAxioms.lean
```

`VerifyAxioms.lean` prints `[PASS]` for every theorem and definition in the namespace `HodgeDiagnostic` and fails (non-zero exit) if any uses an axiom outside `propext`, `Classical.choice`, `Quot.sound`, if a target declared constructive uses any axiom, or if a target declared choice-free uses `Classical.choice`.

Everything in one command, including the check for banned keywords (`sorry`, `admit`, `native_decide`, `axiom` declarations):

```bash
bash scripts/rebuild.sh
```

The CI job additionally replays every module with the kernel replay checker `leanchecker` (shipped inside the pinned toolchain), cross-checks `PrintAxioms.lean` against `VerifyAxioms.lean` with `scripts/check_print_axioms.py`, and checks every `.lean` header with `scripts/lean_header.py` (workflow `Lean header`). Its verification bundle contains `lake-manifest.json` and its SHA-256.

The exact commit of a checkout is `git rev-parse HEAD`. The verification certificate (commit, toolchain, full `VerifyAxioms.lean` output) is generated by the CI job `ci` on every push and shown in its job summary; it is not hand-written here.

## License

Apache-2.0 (see `LICENSE` and `NOTICE`).

The paper is licensed CC BY 4.0 (Zenodo record only; the repository tracks no paper).

## Cite

Benjamin Stanley Frohman, *Prop versus Type for a Schematic Rational Hodge Counterexample: A Kernel-Certified, Zero-Dependency Lean 4 Diagnostic*, Zenodo, 2026, DOI [10.5281/zenodo.25224146](https://doi.org/10.5281/zenodo.25224146). Source: https://github.com/BenFrohman/hodge-diagnostic, commit `b8ad4d7` (also cite the exact commit you use). See [CITATION.cff](CITATION.cff).

## Paper

- Published Zenodo paper (10.5281/zenodo.23627612): [Frohman-Rational-Hodge-Disproof-Type.pdf](paper/Frohman-Rational-Hodge-Disproof-Type.pdf)
