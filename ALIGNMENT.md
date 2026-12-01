# Manuscript-to-Lean Alignment

This document maps all 30 lemmas, propositions and theorems in the former
manuscript to their Lean entry points. It contains no review records and does
not reproduce the manuscript. Numbering follows the manuscript's shared
counter; definitions, remarks, examples and corollaries are outside the scope
of this index.

Declaration names below are relative to `PolyCounterexample`. Source links
refer to the current repository. The current source snapshot passes the full
build and an audit of 35,473 project declarations.

## Main text

| Item | Manuscript label(s) | Lean declarations and source files |
| --- | --- | --- |
| Theorem 1.1 | `thm:main`, `thm:native`, `csimp:r3:nativethm` | [Checked.main_counterexample](PolyCounterexample/Solution/MainCounterexample.lean) — the six-variable polynomial and both evaluations |
| Theorem 1.2 | `thm:quarticintro` | [Checked.quartic_intro](PolyCounterexample/Solution/BlueprintMain.lean) — structure and both evaluations |
| Theorem 2.2 | `prop:s2:negative-evaluation` | [Checked.group_negative](PolyCounterexample/Solution/GroupNegative.lean) — the negative group trace |
| Lemma 3.1 | `lem:centralpowers` | [FiniteRelations.finite_commutator_fifth_powers](PolyCounterexample/Proof/Spectral/FiniteFifthPowers.lean) — the 375 fifth-power relations |
| Proposition 3.2 | `prop:Htransfer` | [Checked.finite_spectral_estimate](PolyCounterexample/Solution/FiniteSpectral.lean) — the finite spectral estimate |
| Lemma 3.3 | `lem:energyiteration` | [Checked.blueprint_energy_iteration](PolyCounterexample/Solution/Filtering.lean) — all iteration lengths and the approximate idempotence bound |
| Lemma 3.4 | `lem:expandingblocks` | [Checked.blueprint_expanding_blocks](PolyCounterexample/Solution/BlueprintAnalysis.lean) — perturbation and corner gap for arbitrary positive unital trace-preserving maps |
| Theorem 3.5 | `thm:interface`, `cor:interface` | [Checked.blueprint_commutant_reconstruction](PolyCounterexample/Solution/BlueprintAnalysis.lean), with the specification [BlueprintCommutantReconstruction](PolyCounterexample/Spec/SectionThree.lean) — all precisions |
| Lemma 4.1 | `lem:Kshort` | [Blueprint.shortIntegerCertificate](PolyCounterexample/Proof/Certificates/ShortWitness/Finish.lean), using [ShortWitness.ChunkIdentity.chunked_certificateResidual_eq_rawResidual](PolyCounterexample/Proof/Certificates/ShortWitness/ChunkIdentity.lean) — the exact short integer certificate |
| Proposition 4.2 | `prop:Ktransfer` | [Checked.integer_spectral_estimate](PolyCounterexample/Solution/IntegerSpectral.lean), [integerMarkovDefect_eq_zero_iff](PolyCounterexample/Spec/IntegerSpectral.lean), [Spectral.integer_exact_spectrum_subset](PolyCounterexample/Proof/Spectral/ExactIntegerGap.lean), and [Spectral.integer_exact_orthogonal_gap](PolyCounterexample/Proof/Spectral/ExactIntegerGap.lean) — the approximate estimate, kernel, exact spectrum and gap |
| Lemma 4.3 | `thm:commrecon` | [Checked.markov_partition_estimate](PolyCounterexample/Solution/MarkovPartition.lean) — the finite weighted Markov partition |
| Lemma 4.4 | `lem:onesidedmixing` | [Checked.blueprint_one_sided_mixing](PolyCounterexample/Solution/BlueprintAnalysis.lean) — both orientations of mixing, together with [Checked.blueprint_central_filter](PolyCounterexample/Solution/BlueprintCentralFilter.lean) for the central filter |
| Lemma 4.6 | `lem:haaroverlap` | [Checked.blueprint_haar_overlap](PolyCounterexample/Solution/BlueprintAnalysis.lean) — both oriented defects, sharp coefficients and the uniform estimate |
| Theorem 4.8 | `thm:normalization` | [Checked.blueprint_normalization](PolyCounterexample/Solution/BlueprintAnalysis.lean) — unconditional revised normalization |
| Theorem 5.1 | `thm:gate`, `lem:gateslack` | [Checked.reflection_estimate98](PolyCounterexample/Solution/Reflection.lean) and [Rigidity.reflection_estimate98_of_blueprint](PolyCounterexample/Proof/Rigidity/BlueprintReflection.lean) — reflection and matrix bounds |
| Lemma 5.2 | `lem:reciprocity` | [Checked.commutator_transport](PolyCounterexample/Solution/FiniteTransport.lean) — commutator transport |
| Lemma 5.3 | `lem:braid` | [Checked.integer_braid_recovery](PolyCounterexample/Solution/FiniteTransport.lean) — integer braid recovery |
| Lemma 5.4 | `lem:integertransport` | [Checked.integer_five_step_transport](PolyCounterexample/Solution/FiniteTransport.lean) — the five-step integer transport |
| Lemma 5.5 | `csimp:r17:lem:core` | [Checked.intermediate_relation_recovery98](PolyCounterexample/Solution/FullRecovery.lean) — recovery from 17 to 98 relations |
| Theorem 5.6 | `csimp:r3:recoverthree` | [Checked.retained_full_recovery98](PolyCounterexample/Solution/FullRecovery.lean) — recovery from 15 to 98 and from 15 to 17 relations |
| Lemma 5.7 | `lem:coverage` | [Checked.finite_sign_rounding](PolyCounterexample/Solution/FiniteSignRounding.lean) — sign rounding |
| Lemma 5.8 | `csimp:r3:roundorder` | [Checked.finite_order_correction](PolyCounterexample/Solution/FiniteOrderCorrection.lean) — finite-order correction |
| Theorem 5.9 | `thm:matrixpositivity` | [Checked.matrix_positive](PolyCounterexample/Solution/Main.lean) — matrix positivity for the final six-variable polynomial |

## Appendices

| Item | Manuscript label(s) | Lean declarations and source files |
| --- | --- | --- |
| Lemma A.2 | `cs:Hbound` | [Checked.quartic_selector_estimate](PolyCounterexample/Solution/QuarticSelectorEstimate.lean), with [Quartic.fifthSymmetry_star](PolyCounterexample/Proof/Quartic/ExactSelector.lean), [Quartic.fifthSymmetry_square](PolyCounterexample/Proof/Quartic/ExactSelector.lean), and [Quartic.fifthSymmetry_selector](PolyCounterexample/Proof/Quartic/ExactSelector.lean) — the selector bound and its symmetry lemmas |
| Lemma A.3 | `csimp:r1:lem:major`, `csimp:r1:majorsection` | [Checked.quartic_majorant](PolyCounterexample/Solution/QuarticEstimates.lean), [Quartic.q14_cyclic_decomposition](PolyCounterexample/Proof/Quartic/Cyclic.lean), [Quartic.fFlat_cyclic_squares](PolyCounterexample/Proof/Quartic/Cyclic.lean), [Quartic.q14_trace_energy](PolyCounterexample/Proof/Quartic/MatrixEnergy.lean), and [Checked.quartic_structure](PolyCounterexample/Solution/QuarticStructure.lean) — the majorant, polynomial-level square decomposition, matrix trace identity and cyclic structure |
| Lemma A.4 | `csimp:r3:polar` | [Checked.quartic_raw_bounds](PolyCounterexample/Solution/QuarticRawBounds.lean) and [Checked.quartic_rounding](PolyCounterexample/Solution/QuarticRounding.lean) — raw bounds and rounding |
| Lemma A.5 | `cs:fourfactor` | [Checked.four_factor_perturbation](PolyCounterexample/Solution/QuarticEstimates.lean) — the four-factor perturbation estimate |
| Theorem A.6 | `thm:quartic`, `csimp:r3:quarticthm` | [Checked.quartic_intro](PolyCounterexample/Solution/BlueprintMain.lean), [Checked.quartic_formal](PolyCounterexample/Solution/QuarticFormal.lean), and [Checked.factor_extension](PolyCounterexample/Solution/FactorExtension.lean) — the quartic construction, formal presentation and factor extension |
| Proposition A.9 | `cs:degreeoptimal` | [Checked.degree_three_minimality](PolyCounterexample/Solution/DegreeMinimality.lean) — degree-three minimality and cyclic squares |
| Theorem B.1 | `thm:twovariables` | [Checked.two_variables](PolyCounterexample/Solution/BlueprintMain.lean) — the two-variable construction and both evaluations |
