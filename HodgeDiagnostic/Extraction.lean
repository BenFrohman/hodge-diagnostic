/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Uniform extraction of the Type-valued triple implies excluded middle.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import HodgeDiagnostic.Basic

/-!
# The elimination restriction, made precise

`Exists` eliminates only into `Prop`. So from `h : RationalCounterexample cl` one cannot,
by pattern matching, build a term of the `Type` `CE cl`.

This file shows that the restriction cannot be removed uniformly without excluded middle.
The argument is Diaconescu's: a uniform function `Nonempty α → α` yields `p ∨ ¬p`.
It uses `propext` and `Quot.sound` (through `funext`) and no choice axiom.
-/

namespace HodgeDiagnostic

/-- Diaconescu: a uniform extraction `Nonempty α → α` over `Type` gives excluded middle. -/
theorem em_of_nonempty_extraction
    (c : ∀ α : Type, Nonempty α → α) (p : Prop) : p ∨ ¬ p := by
  have pick : ∀ P : Bool → Prop, (∃ b, P b) → {b : Bool // P b} :=
    fun P h => c {b : Bool // P b} (h.elim fun b hb => ⟨⟨b, hb⟩⟩)
  have pick_congr : ∀ (P Q : Bool → Prop) (hP : ∃ b, P b) (hQ : ∃ b, Q b), P = Q →
      (pick P hP).1 = (pick Q hQ).1 := by
    intro P Q hP hQ h
    subst h
    rfl
  have hU : ∃ b, (fun b : Bool => b = true ∨ p) b := ⟨true, Or.inl rfl⟩
  have hV : ∃ b, (fun b : Bool => b = false ∨ p) b := ⟨false, Or.inl rfl⟩
  have hu : (pick (fun b : Bool => b = true ∨ p) hU).1 = true ∨ p :=
    (pick (fun b : Bool => b = true ∨ p) hU).2
  have hv : (pick (fun b : Bool => b = false ∨ p) hV).1 = false ∨ p :=
    (pick (fun b : Bool => b = false ∨ p) hV).2
  rcases hu with hu | hp
  · rcases hv with hv | hp
    · right
      intro hp
      have hPQ : (fun b : Bool => b = true ∨ p) = (fun b : Bool => b = false ∨ p) := by
        funext b
        exact propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
      have heq := pick_congr _ _ hU hV hPQ
      rw [hu, hv] at heq
      exact Bool.noConfusion heq
    · exact Or.inl hp
  · exact Or.inl hp

/-- If every `Prop`-valued counterexample could be turned into a `Type`-valued `CE`,
uniformly in the schematic sorts and the map `cl`, then excluded middle would hold. -/
theorem ce_extraction_implies_em
    (ext : ∀ {F : Type} {H : F → Type} {C : F → Type} (cl : ∀ D : F, C D → H D),
      RationalCounterexample cl → CE cl)
    (p : Prop) : p ∨ ¬ p :=
  em_of_nonempty_extraction
    (fun α hα =>
      (ext (F := α) (H := fun _ => Unit) (C := fun _ => Empty) (fun _ e => nomatch e)
        (by
          obtain ⟨a⟩ := hα
          exact ⟨a, (), fun z _ => nomatch z⟩)).D)
    p

/-!
## A computable extraction under explicit hypotheses

Extraction can be done, and in general (uniformly) it needs choice: a uniform one implies excluded
middle (above). Under explicit Encodable and DecidablePred hypotheses it is choice-free: when the
search space is enumerable and the property decidable, the first enumerated witness is canonical.

This package has no dependencies, so Mathlib's `Encodable` is not available; a minimal class of
the same shape is defined below, with `Encodable.choose` the unbounded search for the least code
of a witness. Termination comes from the accessibility proof built from the `Prop` existential;
`Acc` eliminates into `Type`.
-/

/-- A type with a code in `Nat` and a decoder (the shape of Mathlib's `Encodable`; this package
has no dependencies, so the minimal class is defined here). -/
class Encodable (α : Type) where
  /-- the code of an element -/
  encode : α → Nat
  /-- the partial decoder -/
  decode : Nat → Option α
  /-- decoding the code of `a` returns `a` -/
  decode_encode : ∀ a, decode (encode a) = some a

namespace Encodable

section Search
variable (q : Nat → Prop) [DecidablePred q]

/-- Search step: `a` is the successor of a failing `b`. -/
def Step (a b : Nat) : Prop := a = b + 1 ∧ ¬ q b

omit [DecidablePred q] in
/-- Every start point from which a witness is reachable is accessible. -/
theorem acc_step (m : Nat) (hm : q m) :
    ∀ k n, n + k = m → Acc (Step q) n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    refine Acc.intro n fun b hb => ?_
    exfalso
    have hnm : n = m := hn
    exact hb.2 (hnm.symm ▸ hm)
  | succ k ih =>
    intro n hn
    refine Acc.intro n fun b hb => ?_
    have hb1 : b = n + 1 := hb.1
    exact ih b (by rw [hb1, Nat.add_right_comm]; exact hn)

/-- The accessible naturals, ordered by the search step. -/
abbrev Reach : Type := {n : Nat // Acc (Step q) n}

omit [DecidablePred q] in
theorem wf_reach : WellFounded (fun x y : Reach q => Step q x.1 y.1) :=
  ⟨fun x => by
    obtain ⟨n, hn⟩ := x
    induction hn with
    | intro n h ih => exact Acc.intro _ fun y hy => ih y.1 hy⟩

/-- The least `n` (from a given start) satisfying `q`, by well-founded recursion on `Acc`. -/
def searchAux : Reach q → {m // q m} :=
  (wf_reach q).fix fun x ih =>
    if h : q x.1 then ⟨x.1, h⟩
    else ih ⟨x.1 + 1, x.2.inv ⟨rfl, h⟩⟩ ⟨rfl, h⟩

/-- The least code satisfying `q`, from a `Prop` existential. -/
def search (h : ∃ n, q n) : {m // q m} :=
  searchAux q ⟨0, h.elim fun m hm => acc_step q m hm m 0 (Nat.zero_add m)⟩

end Search

section Choose
variable {α : Type} [Encodable α] (p : α → Prop) [DecidablePred p]

/-- `n` is the code of an element satisfying `p`. -/
def Hit (n : Nat) : Prop := (decode n : Option α).elim False p

/-- Decidability of `Hit p`. -/
instance : DecidablePred (Hit p) := fun n =>
  match hd : (decode n : Option α) with
  | none => isFalse (by intro hq; unfold Hit at hq; rw [hd] at hq; exact hq)
  | some a =>
    if hp : p a then isTrue (by unfold Hit; rw [hd]; exact hp)
    else isFalse (by intro hq; unfold Hit at hq; rw [hd] at hq; exact hp hq)

/-- From a hit code, read off the decoded element together with its property. -/
def ofHit (n : Nat) (hq : Hit p n) : {a : α // p a} :=
  match hd : (decode n : Option α) with
  | some a => ⟨a, by unfold Hit at hq; rw [hd] at hq; exact hq⟩
  | none => False.elim (by unfold Hit at hq; rw [hd] at hq; exact hq)

/-- The first enumerated witness of a decidable predicate, from a `Prop` existential. -/
def choose (h : ∃ a, p a) : α :=
  let s := search (Hit p) (h.elim fun a ha =>
      ⟨encode a, by unfold Hit; rw [decode_encode]; exact ha⟩)
  (ofHit p s.1 s.2).1

theorem choose_spec (h : ∃ a, p a) : p (choose p h) :=
  (ofHit p _ _).2

end Choose
end Encodable

section Computable

variable {Fourfold : Type} {HodgeClass : Fourfold → Type} {Cycle : Fourfold → Type}
  (cl : ∀ D : Fourfold, Cycle D → HodgeClass D)

/-- Type-level extraction under explicit hypotheses. The candidate sort is the pair
sort `Σ D, HodgeClass D` (host and class), which must be enumerable, and the missing-cycle
predicate on it must be decidable. The result is the first enumerated counterexample; no
choice axiom is used. Compare `ceOfCounterexample`, which uses `Classical.choice`. -/
def ceOfCounterexampleComputable
    [Encodable (Σ D : Fourfold, HodgeClass D)]
    [DecidablePred (fun s : (Σ D : Fourfold, HodgeClass D) =>
      ∀ z : Cycle s.1, cl s.1 z = s.2 → False)]
    (h : RationalCounterexample cl) : CE cl :=
  let s := Encodable.choose
    (fun s : (Σ D : Fourfold, HodgeClass D) => ∀ z : Cycle s.1, cl s.1 z = s.2 → False)
    (h.elim fun D hD => hD.elim fun γ hγ => ⟨⟨D, γ⟩, hγ⟩)
  ⟨s.1, s.2, Encodable.choose_spec
    (fun s : (Σ D : Fourfold, HodgeClass D) => ∀ z : Cycle s.1, cl s.1 z = s.2 → False)
    (h.elim fun D hD => hD.elim fun γ hγ => ⟨⟨D, γ⟩, hγ⟩)⟩

/-- The computable extraction is a section of `CE.toRationalCounterexample`: it forgets back to the
given proof. -/
theorem ceOfCounterexampleComputable_spec
    [Encodable (Σ D : Fourfold, HodgeClass D)]
    [DecidablePred (fun s : (Σ D : Fourfold, HodgeClass D) =>
      ∀ z : Cycle s.1, cl s.1 z = s.2 → False)]
    (h : RationalCounterexample cl) :
    (ceOfCounterexampleComputable cl h).toRationalCounterexample = h :=
  rfl

/-- The extraction does not depend on which proof of the existential is supplied. -/
theorem ceOfCounterexampleComputable_irrel
    [Encodable (Σ D : Fourfold, HodgeClass D)]
    [DecidablePred (fun s : (Σ D : Fourfold, HodgeClass D) =>
      ∀ z : Cycle s.1, cl s.1 z = s.2 → False)]
    (h h' : RationalCounterexample cl) :
    ceOfCounterexampleComputable cl h = ceOfCounterexampleComputable cl h' :=
  rfl

/-- Agreement with the classical extraction whenever the `Type` form is a subsingleton
(in particular when the counterexample is unique). -/
theorem ceOfCounterexampleComputable_eq_of_subsingleton
    [Encodable (Σ D : Fourfold, HodgeClass D)]
    [DecidablePred (fun s : (Σ D : Fourfold, HodgeClass D) =>
      ∀ z : Cycle s.1, cl s.1 z = s.2 → False)]
    [Subsingleton (CE cl)] (h : RationalCounterexample cl) :
    ceOfCounterexampleComputable cl h = ceOfCounterexample cl h :=
  Subsingleton.elim _ _

end Computable

end HodgeDiagnostic
