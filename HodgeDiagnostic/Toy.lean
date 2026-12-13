/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

A toy instance separating the Prop form from the Type form.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import HodgeDiagnostic.Basic

/-!
# Toy separation

Host sort `Bool`, trivial class sort `Unit`, empty cycle sort. This is a linear-algebra-free
sentinel. It is not a variety, and nothing here bears on the Hodge conjecture.

* The `Prop` form is a subsingleton: any two proofs are equal.
* The `Type` form has two distinct terms, which differ in their data field `D`.
-/

namespace HodgeDiagnostic
namespace Toy

/-- The toy cycle-class map out of the empty sort. -/
def toyCl : ∀ _ : Bool, Empty → Unit := fun _ e => nomatch e

/-- The toy `Type`-valued counterexample type. -/
abbrev ToyCE : Type := @CE Bool (fun _ => Unit) (fun _ => Empty) toyCl

/-- Host `true`. -/
def ceTrue : ToyCE := ⟨true, (), fun z _ => nomatch z⟩

/-- Host `false`. -/
def ceFalse : ToyCE := ⟨false, (), fun z _ => nomatch z⟩

theorem toy_rationalCounterexample :
    @RationalCounterexample Bool (fun _ => Unit) (fun _ => Empty) toyCl :=
  ceTrue.toRationalCounterexample

/-- The two triples are different. -/
theorem ceTrue_ne_ceFalse : ceTrue ≠ ceFalse := by
  intro h
  have h2 : true = false := congrArg CE.D h
  exact Bool.noConfusion h2

/-- The `Type` form is not a subsingleton, even though the `Prop` form is. -/
theorem toy_ce_not_subsingleton : ¬ Subsingleton ToyCE := by
  intro ⟨h⟩
  exact ceTrue_ne_ceFalse (h ceTrue ceFalse)

/-- The `Prop` form of the same toy is a subsingleton. -/
theorem toy_counterexample_subsingleton :
    Subsingleton (@RationalCounterexample Bool (fun _ => Unit) (fun _ => Empty) toyCl) :=
  rationalCounterexample_subsingleton _

end Toy
end HodgeDiagnostic
