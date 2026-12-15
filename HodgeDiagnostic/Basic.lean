/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Basic definitions and the constructive and classical comparison maps.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

/-!
# The two shapes of a rational Hodge counterexample

Schematic sorts (taken as parameters, not a named fourfold):

* `Fourfold : Type`
* `HodgeClass D : Type` for each `D : Fourfold`
* `Cycle D : Type` for each `D`
* `cl : ∀ D, Cycle D → HodgeClass D` the cycle-class map

Two objects are compared.

* `RationalCounterexample cl : Prop` is the existential statement. It is the name used in
  the Lean file `Disproof/Type.lean` of the repository HodgeDisproof (Zenodo
  10.5281/zenodo.23627612). A term of it is a proof, and proofs are irrelevant.
* `CE cl : Type` is the triple `⟨D_bad, γ_bad, miss⟩` named `CE` in the ledger of the
  repository HODGE-DISPROOF. A term of it carries data.

Nothing here supplies a term of either. No Hodge-theoretic claim is made.
-/

namespace HodgeDiagnostic

variable {Fourfold : Type} {HodgeClass : Fourfold → Type} {Cycle : Fourfold → Type}
  (cl : ∀ D : Fourfold, Cycle D → HodgeClass D)

/-- Rational Hodge (schematic): every class is the image of a cycle. -/
def RationalHodge : Prop :=
  ∀ D : Fourfold, ∀ γ : HodgeClass D, ∃ z : Cycle D, cl D z = γ

/-- Constructive negation: a function, not a triple. -/
def RationalHodgeNegation : Prop :=
  RationalHodge cl → False

/-- The existential counterexample. Its sort is `Prop`. -/
def RationalCounterexample : Prop :=
  ∃ D : Fourfold, ∃ γ : HodgeClass D, ∀ z : Cycle D, cl D z = γ → False

/-- The data-carrying counterexample (ledger name `CE`). Its sort is `Type`:
the host `D` and the class `γ` are data, and `miss` is the missing-cycle proof. -/
structure CE where
  /-- the host `D_bad` -/
  D : Fourfold
  /-- the class `γ_bad` on `D_bad` -/
  γ : HodgeClass D
  /-- field 3: no cycle maps to `γ_bad` -/
  miss : ∀ z : Cycle D, cl D z = γ → False

/-- The same triple written as a dependent pair (`PSigma` lives in `Sort`). -/
abbrev CESigma : Type :=
  Σ' D : Fourfold, Σ' γ : HodgeClass D, ∀ z : Cycle D, cl D z = γ → False

/-- Convert the structure to the dependent pair. -/
def CE.toSigma (c : CE cl) : CESigma cl :=
  ⟨c.D, c.γ, c.miss⟩

/-- Convert the dependent pair to the structure. -/
def CESigma.toCE (s : CESigma cl) : CE cl :=
  ⟨s.1, s.2.1, s.2.2⟩

theorem CE.toSigma_toCE (c : CE cl) : c.toSigma.toCE = c := rfl

theorem CESigma.toCE_toSigma (s : CESigma cl) : s.toCE.toSigma = s := rfl

/-- Sorts: the existential form is a `Prop`, the triple is a `Type`. -/
example : Prop := RationalCounterexample cl

example : Type := CE cl

/-- Proof irrelevance: any two proofs of the `Prop` form are equal. -/
theorem rationalCounterexample_subsingleton : Subsingleton (RationalCounterexample cl) :=
  ⟨fun _ _ => rfl⟩

/-- Constructive: a triple gives the existential statement (forgetting the data). -/
theorem CE.toRationalCounterexample (c : CE cl) : RationalCounterexample cl :=
  ⟨c.D, c.γ, c.miss⟩

/-- The `Prop` form is inhabited exactly when the `Type` form is nonempty. Constructive. -/
theorem nonempty_ce_iff : Nonempty (CE cl) ↔ RationalCounterexample cl :=
  ⟨fun ⟨c⟩ => c.toRationalCounterexample,
   fun ⟨D, γ, p⟩ => ⟨⟨D, γ, p⟩⟩⟩

/-- The same equivalence, oriented from the `Prop` form to the `Type` form.
The forward direction eliminates the `Prop` existential into `Nonempty (CE cl)`, which is
itself a `Prop`, so no choice is needed; the backward direction is `Nonempty.elim`.
Constructive. -/
theorem rationalCounterexample_iff_nonempty_CE :
    RationalCounterexample cl ↔ Nonempty (CE cl) :=
  ⟨fun ⟨D, γ, p⟩ => ⟨⟨D, γ, p⟩⟩,
   fun h => h.elim fun c => c.toRationalCounterexample⟩

/-- Constructive: a triple yields a function. -/
theorem CE.toNegation (c : CE cl) : RationalHodgeNegation cl := by
  intro hHodge
  obtain ⟨z, hz⟩ := hHodge c.D c.γ
  exact c.miss z hz

/-- Constructive: the existential statement yields the function. -/
theorem counterexample_to_negation :
    RationalCounterexample cl → RationalHodgeNegation cl := by
  intro h hHodge
  obtain ⟨D, γ, p⟩ := h
  obtain ⟨z, hz⟩ := hHodge D γ
  exact p z hz

/-- Classical: a function yields the existential statement. The only classical step. -/
theorem negation_to_counterexample :
    RationalHodgeNegation cl → RationalCounterexample cl := by
  intro hNeg
  have h1 : ¬ ∀ D : Fourfold, ∀ γ : HodgeClass D, ∃ z : Cycle D, cl D z = γ := hNeg
  obtain ⟨D, hD⟩ := Classical.not_forall.mp h1
  obtain ⟨γ, hγ⟩ := Classical.not_forall.mp hD
  exact ⟨D, γ, fun z hz => hγ ⟨z, hz⟩⟩

/-- The negation and the existential statement are classically equivalent. -/
theorem counterexample_iff_negation :
    RationalCounterexample cl ↔ RationalHodgeNegation cl :=
  ⟨counterexample_to_negation cl, negation_to_counterexample cl⟩

/-- Classical extraction: from the `Prop` form to a `Type`-valued triple.
This uses `Classical.choice` and is not a computable operation. -/
noncomputable def ceOfCounterexample (h : RationalCounterexample cl) : CE cl :=
  Classical.choice ((nonempty_ce_iff cl).mpr h)

end HodgeDiagnostic
