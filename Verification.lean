import PolyCounterexample
import Lean.Util.CollectAxioms

/-! Audit the axiom dependencies of public and private project declarations in the proof root.
The individual reports below also expose the dependency set of the manuscript entry points. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "PolyCounterexample." ||
        name.toString.startsWith "_private.PolyCounterexample." then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
      checked := checked + 1
  logInfo m!"All {checked} project declarations passed the axiom whitelist."

#print axioms PolyCounterexample.Checked.f_structure
#print axioms PolyCounterexample.Checked.word_audit
#print axioms PolyCounterexample.Checked.signal_readout
#print axioms PolyCounterexample.Checked.retained_readout
#print axioms PolyCounterexample.Checked.matrix_reconstruction
#print axioms PolyCounterexample.Checked.integer_spectral_estimate
#print axioms PolyCounterexample.Spectral.integer_exact_spectrum_subset
#print axioms PolyCounterexample.Spectral.integer_exact_orthogonal_gap
#print axioms PolyCounterexample.Checked.finite_spectral_estimate
#print axioms PolyCounterexample.Checked.spectral_filtering_estimate
#print axioms PolyCounterexample.Checked.blueprint_energy_iteration
#print axioms PolyCounterexample.Checked.blueprint_expanding_blocks
#print axioms PolyCounterexample.Checked.blueprint_one_sided_mixing
#print axioms PolyCounterexample.Checked.blueprint_central_filter
#print axioms PolyCounterexample.Checked.blueprint_haar_overlap
#print axioms PolyCounterexample.Checked.blueprint_median_comparison
#print axioms PolyCounterexample.Checked.blueprint_normalization
#print axioms PolyCounterexample.Checked.blueprint_normalization_of_median
#print axioms PolyCounterexample.Blueprint.exists_unique_blueprint_median
#print axioms PolyCounterexample.Blueprint.haarDefect_le_sq_of_near
#print axioms PolyCounterexample.Blueprint.exists_unitary_haar_probability
#print axioms PolyCounterexample.Blueprint.median_reverse_sum
#print axioms PolyCounterexample.Blueprint.median_forward_sum
#print axioms PolyCounterexample.Checked.spectral_correction_estimate
#print axioms PolyCounterexample.Checked.approximate_commutants
#print axioms PolyCounterexample.Checked.finite_mixing_estimate
#print axioms PolyCounterexample.Checked.center_invariance_estimate
#print axioms PolyCounterexample.Checked.markov_partition_estimate
#print axioms PolyCounterexample.Checked.central_partition_estimate
#print axioms PolyCounterexample.Checked.relative_correction
#print axioms PolyCounterexample.Checked.conditional_median_stability
#print axioms PolyCounterexample.Checked.relative_reverse_estimate
#print axioms PolyCounterexample.Checked.quantitative_normalization
#print axioms PolyCounterexample.Checked.spectral_tolerance_budget
#print axioms PolyCounterexample.Checked.algebra_error_budget
#print axioms PolyCounterexample.Checked.full_relations_count
#print axioms PolyCounterexample.Checked.intermediate_relation_recovery98
#print axioms PolyCounterexample.Checked.retained_full_recovery98
#print axioms PolyCounterexample.Checked.full_relations_count98
#print axioms PolyCounterexample.Checked.reflection_estimate98
#print axioms PolyCounterexample.Rigidity.reflection_estimate98_of_blueprint
#print axioms PolyCounterexample.Checked.reflection_estimate
#print axioms PolyCounterexample.Rigidity.commutator_transport
#print axioms PolyCounterexample.Checked.commutator_transport
#print axioms PolyCounterexample.Checked.integer_braid_recovery
#print axioms PolyCounterexample.Checked.integer_five_step_transport
#print axioms PolyCounterexample.Checked.retained_to_intermediate
#print axioms PolyCounterexample.Checked.intermediate_relation_recovery
#print axioms PolyCounterexample.Checked.retained_full_recovery
#print axioms PolyCounterexample.Checked.matrix_sign_rounding
#print axioms PolyCounterexample.Checked.finite_order_correction
#print axioms PolyCounterexample.Checked.matrix_positive
#print axioms PolyCounterexample.Checked.group_negative
#print axioms PolyCounterexample.GroupModel.f19_originalTrace
#print axioms PolyCounterexample.Checked.quadratic_separation
#print axioms PolyCounterexample.Checked.main_counterexample
#print axioms PolyCounterexample.Checked.quartic_intro
#print axioms PolyCounterexample.Checked.two_variables
#print axioms PolyCounterexample.Checked.quartic_structure
#print axioms PolyCounterexample.Checked.quartic_negative
#print axioms PolyCounterexample.Checked.quartic_raw_bounds
#print axioms PolyCounterexample.Checked.quartic_rounding
#print axioms PolyCounterexample.Checked.quartic_separation
#print axioms PolyCounterexample.Checked.quartic_large_penalty
#print axioms PolyCounterexample.Checked.quartic_matrix_positive
#print axioms PolyCounterexample.Checked.quartic_formal
#print axioms PolyCounterexample.Checked.two_variable_structure
#print axioms PolyCounterexample.Checked.two_variable_matrix_positive
#print axioms PolyCounterexample.TwoVariable.interpolation_determinant
#print axioms PolyCounterexample.TwoVariable.interpolation_inverse_right
#print axioms PolyCounterexample.TwoVariable.interpolation_inverse_left
#print axioms PolyCounterexample.Checked.quartic_selector_estimate
#print axioms PolyCounterexample.Quartic.matrix_selector_estimate
#print axioms PolyCounterexample.Quartic.rounded_fifth_bound
#print axioms PolyCounterexample.Quartic.exists_reversal_correction
#print axioms PolyCounterexample.Quartic.correct_core_time
#print axioms PolyCounterexample.Quartic.correct_core_symmetry
#print axioms PolyCounterexample.Quartic.core_seed_of_quadratic_equations
#print axioms PolyCounterexample.Checked.quartic_majorant
#print axioms PolyCounterexample.Quartic.q14_cyclic_decomposition
#print axioms PolyCounterexample.Quartic.fFlat_cyclic_squares
#print axioms PolyCounterexample.Checked.four_factor_perturbation
#print axioms PolyCounterexample.Quartic.fFlat_hermitian
#print axioms PolyCounterexample.Quartic.omegaFlat_eq_scale
#print axioms PolyCounterexample.GroupModel.regularAlgebra_injective
#print axioms PolyCounterexample.GroupModel.groupVonNeumann_trace_commute
#print axioms PolyCounterexample.GroupModel.groupVonNeumann_trace_faithful
#print axioms PolyCounterexample.GroupModel.groupVonNeumann_finite
#print axioms PolyCounterexample.GroupModel.groupVonNeumann_WOT_closed
#print axioms PolyCounterexample.GroupModel.regularTrace_WOT_continuous
#print axioms PolyCounterexample.quadratic_word_penalty
#print axioms PolyCounterexample.GroupModel.sixTuple_involutions
#print axioms PolyCounterexample.GroupModel.sixTuple_retained_relators
#print axioms PolyCounterexample.GroupModel.sixTuple_literal_penalties
#print axioms PolyCounterexample.GroupModel.originalSignal_ne_one
#print axioms PolyCounterexample.GroupModel.original_signal_trace
#print axioms PolyCounterexample.GroupModel.original_commutator_trace
#print axioms PolyCounterexample.GroupModel.groupTrace_positive
#print axioms PolyCounterexample.GroupModel.theta_elem
#print axioms PolyCounterexample.GroupModel.enlargedSignal_ne_one
#print axioms PolyCounterexample.GroupModel.enlarged_signal_trace
#print axioms PolyCounterexample.GroupModel.enlarged_commutator_trace
#print axioms PolyCounterexample.GroupModel.transposition_product_cube
#print axioms PolyCounterexample.GroupModel.gluingToGamma_range
#print axioms PolyCounterexample.GroupModel.gammaInLambda_injective
#print axioms PolyCounterexample.GroupModel.lambdaSignal_ne_one
#print axioms PolyCounterexample.GroupModel.lambdaS_swaps_z_x
#print axioms PolyCounterexample.Normalization.normalization_center_bound
#print axioms PolyCounterexample.Normalization.exists_unitary_near_expectation
#print axioms PolyCounterexample.Spectral.spectral_correction_smoothing
#print axioms PolyCounterexample.Spectral.spectral_projection_improvement
#print axioms PolyCounterexample.Spectral.spectral_selection_bounds
#print axioms PolyCounterexample.Spectral.spectral_projection_orthogonalization
#print axioms PolyCounterexample.f_trace_ge_one_of_large_penalty
#print axioms PolyCounterexample.FiniteRelations.finite_commutator_fifth_powers
#print axioms PolyCounterexample.FinitePair.pair_polynomial

#print axioms PolyCounterexample.Checked.two_variable_negative
#print axioms PolyCounterexample.Checked.one_variable_minimality
#print axioms PolyCounterexample.Checked.analytic_weak_separation
#print axioms PolyCounterexample.Checked.completed_weak_separation
#print axioms PolyCounterexample.Checked.factor_extension
#print axioms PolyCounterexample.Checked.degree_three_minimality
#print axioms PolyCounterexample.Checked.finite_sign_rounding
#print axioms PolyCounterexample.Checked.original_moment_obstruction
#print axioms PolyCounterexample.Checked.original_not_matrix_approximable
#print axioms PolyCounterexample.TwoVariable.witnessY_original_norm_bound
#print axioms PolyCounterexample.Checked.concrete_hyperfinite_factor
#print axioms PolyCounterexample.Checked.concrete_factor_matrix_moments
#print axioms PolyCounterexample.Checked.original_connes_obstruction
#print axioms PolyCounterexample.TracialUltrapower.trace_one
#print axioms PolyCounterexample.TracialUltrapower.trace_star
#print axioms PolyCounterexample.TracialUltrapower.trace_mul_comm
#print axioms PolyCounterexample.TracialUltrapower.trace_positive
#print axioms PolyCounterexample.TracialUltrapower.trace_faithful
#print axioms PolyCounterexample.TracialUltrapower.nullIdeal_isClosed
