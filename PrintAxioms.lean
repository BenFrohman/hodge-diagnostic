/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Independent double-check of `VerifyAxioms.lean`: the built-in `#print axioms` command is run
explicitly on each of the 24 explicit targets of `VerifyAxioms.lean`.
Run: lake env lean PrintAxioms.lean

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import HodgeDiagnostic

#print axioms HodgeDiagnostic.CE.toSigma_toCE
#print axioms HodgeDiagnostic.CESigma.toCE_toSigma
#print axioms HodgeDiagnostic.rationalCounterexample_subsingleton
#print axioms HodgeDiagnostic.CE.toRationalCounterexample
#print axioms HodgeDiagnostic.nonempty_ce_iff
#print axioms HodgeDiagnostic.rationalCounterexample_iff_nonempty_CE
#print axioms HodgeDiagnostic.CE.toNegation
#print axioms HodgeDiagnostic.counterexample_to_negation
#print axioms HodgeDiagnostic.Toy.toy_rationalCounterexample
#print axioms HodgeDiagnostic.Toy.ceTrue_ne_ceFalse
#print axioms HodgeDiagnostic.Toy.toy_ce_not_subsingleton
#print axioms HodgeDiagnostic.Toy.toy_counterexample_subsingleton
#print axioms HodgeDiagnostic.negation_to_counterexample
#print axioms HodgeDiagnostic.counterexample_iff_negation
#print axioms HodgeDiagnostic.ceOfCounterexample
#print axioms HodgeDiagnostic.em_of_nonempty_extraction
#print axioms HodgeDiagnostic.ce_extraction_implies_em
#print axioms HodgeDiagnostic.Encodable.search
#print axioms HodgeDiagnostic.Encodable.choose
#print axioms HodgeDiagnostic.Encodable.choose_spec
#print axioms HodgeDiagnostic.ceOfCounterexampleComputable
#print axioms HodgeDiagnostic.ceOfCounterexampleComputable_spec
#print axioms HodgeDiagnostic.ceOfCounterexampleComputable_irrel
#print axioms HodgeDiagnostic.ceOfCounterexampleComputable_eq_of_subsingleton
