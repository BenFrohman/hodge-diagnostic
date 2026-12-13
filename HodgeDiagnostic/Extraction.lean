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

end HodgeDiagnostic
