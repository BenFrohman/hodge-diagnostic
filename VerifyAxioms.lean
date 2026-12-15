/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Axiom check for every theorem and definition in the namespace `HodgeDiagnostic`.
Run: lake env lean VerifyAxioms.lean   (exit code 0 only if every target passes).

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Lean
import HodgeDiagnostic

open Lean Elab Command

/-- Allowed axioms: the three standard ones. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Targets that must have an empty axiom list (constructive). -/
def constructiveTargets : List Name :=
  [`HodgeDiagnostic.CE.toSigma_toCE, `HodgeDiagnostic.CESigma.toCE_toSigma,
   `HodgeDiagnostic.rationalCounterexample_subsingleton,
   `HodgeDiagnostic.CE.toRationalCounterexample, `HodgeDiagnostic.nonempty_ce_iff,
   `HodgeDiagnostic.rationalCounterexample_iff_nonempty_CE,
   `HodgeDiagnostic.CE.toNegation, `HodgeDiagnostic.counterexample_to_negation,
   `HodgeDiagnostic.Toy.toy_rationalCounterexample,
   `HodgeDiagnostic.Toy.ceTrue_ne_ceFalse, `HodgeDiagnostic.Toy.toy_ce_not_subsingleton,
   `HodgeDiagnostic.Toy.toy_counterexample_subsingleton,
   `HodgeDiagnostic.Encodable.search, `HodgeDiagnostic.Encodable.choose,
   `HodgeDiagnostic.Encodable.choose_spec, `HodgeDiagnostic.ceOfCounterexampleComputable,
   `HodgeDiagnostic.ceOfCounterexampleComputable_spec,
   `HodgeDiagnostic.ceOfCounterexampleComputable_irrel]

/-- Targets that must use exactly `Classical.choice` (plus possibly the other standard ones). -/
def classicalTargets : List Name :=
  [`HodgeDiagnostic.negation_to_counterexample, `HodgeDiagnostic.counterexample_iff_negation,
   `HodgeDiagnostic.ceOfCounterexample,
   `HodgeDiagnostic.ceOfCounterexampleComputable_eq_of_subsingleton]

/-- Targets that use only `propext` / `Quot.sound` (Diaconescu), no choice. -/
def diaconescuTargets : List Name :=
  [`HodgeDiagnostic.em_of_nonempty_extraction, `HodgeDiagnostic.ce_extraction_implies_em]

/-- A name is a user-facing theorem or definition of this package. -/
def isPackageDecl (env : Environment) (n : Name) : Bool :=
  (`HodgeDiagnostic).isPrefixOf n && !n.isInternal && !n.isInternalDetail &&
  match env.find? n with
  | some (.thmInfo _) => true
  | some (.defnInfo _) => true
  | _ => false

elab "#verify_axioms" : command => do
  let env ← getEnv
  let explicit := constructiveTargets ++ classicalTargets ++ diaconescuTargets
  let mut failed : Nat := 0
  -- 1. every explicit target must exist and use only allowed axioms
  for n in explicit do
    unless env.contains n do
      logError m!"[FAIL] {n}: not found"
      failed := failed + 1
      continue
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    let mustBeEmpty := constructiveTargets.contains n
    let mustAvoidChoice := diaconescuTargets.contains n
    if !bad.isEmpty then
      logError m!"[FAIL] {n}: non-standard axioms {bad.toList}"
      failed := failed + 1
    else if mustBeEmpty && !axs.isEmpty then
      logError m!"[FAIL] {n}: expected no axioms, found {axs.toList}"
      failed := failed + 1
    else if mustAvoidChoice && axs.contains `Classical.choice then
      logError m!"[FAIL] {n}: unexpected Classical.choice {axs.toList}"
      failed := failed + 1
    else
      logInfo m!"[PASS] {n}  axioms: {axs.toList}"
  -- 2. every other package declaration (theorems and definitions) must also be standard-only
  let rest := ((env.constants.toList.map (·.1)).filter
    (fun n => isPackageDecl env n && !explicit.contains n)).toArray.qsort
    (fun a b => a.toString < b.toString)
  for n in rest do
    do
      let axs ← liftCoreM (collectAxioms n)
      let bad := axs.filter (fun a => !allowedAxioms.contains a)
      if bad.isEmpty then
        logInfo m!"[PASS] {n}  axioms: {axs.toList}"
      else
        logError m!"[FAIL] {n}: non-standard axioms {bad.toList}"
        failed := failed + 1
  if failed == 0 then
    logInfo m!"[PASS] all targets: standard axioms only"
  else
    throwError "[FAIL] {failed} target(s) failed"

#verify_axioms
