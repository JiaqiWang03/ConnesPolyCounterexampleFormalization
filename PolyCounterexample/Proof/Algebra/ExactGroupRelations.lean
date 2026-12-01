module

public import PolyCounterexample.Proof.Algebra.SixReadout
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- Commuting group elements have trivial commutator. -/
theorem commutator_eq_one_of_commute {G : Type*} [Group G] {u v : G} (h : Commute u v) :
    u*v*u⁻¹*v⁻¹ = 1 := by rw [h.eq]; group

/-- All fifteen retained relations hold at the specified six elements of Λ. -/
theorem sixTuple_retained_relators (i : Fin 15) : sixEvaluation (retainedRelator i) = 1 := by
  fin_cases i
  · change sixEvaluation (Readout.t^6) = 1
    rw [map_pow,sixEvaluation_t,← map_pow,tGamma_six,map_one]
  · change sixEvaluation ((Readout.q*Readout.s)^3) = 1
    simpa only [map_pow,map_mul,sixEvaluation_q,sixEvaluation_s] using lambdaQS_cube
  · change sixEvaluation (Readout.commutator Readout.t Readout.x) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_t,sixEvaluation_x] using
      commutator_eq_one_of_commute (tGamma_commutes_x.map gammaInLambda)
  · change sixEvaluation (Readout.commutator Readout.a Readout.x) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_a,sixEvaluation_x] using
      commutator_eq_one_of_commute (aGamma_commutes_x.map gammaInLambda)
  · change sixEvaluation (Readout.commutator Readout.z Readout.z2) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_z,sixEvaluation_z2] using
      commutator_eq_one_of_commute ((zGamma_commute 0 1).map gammaInLambda)
  · change sixEvaluation (Readout.commutator Readout.d Readout.x) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_d,sixEvaluation_x] using
      commutator_eq_one_of_commute (commutatorGamma_commutes_x.map gammaInLambda)
  · change sixEvaluation (Readout.commutator Readout.d Readout.z2) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_d,sixEvaluation_z2] using
      commutator_eq_one_of_commute ((commutatorGamma_commutes_z 1).map gammaInLambda)
  · change sixEvaluation (Readout.z^5) = 1
    rw [map_pow,sixEvaluation_z,← map_pow,zGamma_fifth,map_one]
  · change sixEvaluation (Readout.commutator Readout.a Readout.b) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_a,sixEvaluation_b] using
      commutator_eq_one_of_commute (aGamma_commutes_b.map gammaInLambda)
  · change sixEvaluation (Readout.commutator Readout.b Readout.aPlus) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_b,sixEvaluation_aPlus] using
      commutator_eq_one_of_commute (bGamma_commutes_aPlus.map gammaInLambda)
  · change sixEvaluation (Readout.a*Readout.aPlus*star (Readout.b*Readout.aPlus*Readout.a)) = 1
    simp only [sixEvaluation.map_mul,sixEvaluation_star,sixEvaluation_a,sixEvaluation_aPlus,
      sixEvaluation_b,← gammaInLambda.map_mul,← gammaInLambda.map_inv,aGamma_aPlus_crossing,
      mul_inv_cancel,map_one]
  · change sixEvaluation (Readout.commutator Readout.a Readout.z) = 1
    simp only [sixEvaluation_commutator,sixEvaluation_a,sixEvaluation_z,
      ← gammaInLambda.map_inv,← gammaInLambda.map_mul,aGamma_conjugate_z0,mul_inv_cancel,map_one]
  · change sixEvaluation (Readout.commutator Readout.a Readout.z3) = 1
    simp only [sixEvaluation_commutator,sixEvaluation_a,sixEvaluation_z3,
      ← gammaInLambda.map_inv,← gammaInLambda.map_mul,aGamma_conjugate_z3,mul_inv_cancel,map_one]
  · change sixEvaluation (Readout.a*Readout.z2*star Readout.a*star Readout.p) = 1
    simp only [sixEvaluation.map_mul,sixEvaluation_star,sixEvaluation_a,sixEvaluation_z2,sixEvaluation_p,
      ← gammaInLambda.map_inv,← gammaInLambda.map_mul,aGamma_conjugate_z2,mul_inv_cancel,map_one]
  · change sixEvaluation (Readout.commutator Readout.v Readout.z) = 1
    simpa only [sixEvaluation_commutator,sixEvaluation_v,sixEvaluation_z] using
      commutator_eq_one_of_commute ((vGamma_commutes_z 0).map gammaInLambda)

/-- The six-tuple satisfies every literal penalty relation exactly. -/
theorem sixTuple_literal_penalties : ∀ w ∈ penaltyWords, FreeMonoid.lift sixTuple w = 1 :=
  literal_penalties_of_exact_relators sixTuple sixTuple_involutions sixTuple_retained_relators

/-- Exact group-algebra evaluation of the original polynomial, with no extra hypotheses. -/
theorem concrete_polynomial_negative :
    groupTrace (eval (fun j => groupUnit (sixTuple j)) f) = -1 := by
  apply group_polynomial_negative sixTuple sixTuple_involutions sixTuple_literal_penalties
  change sixEvaluation omega ≠ 1
  rw [sixEvaluation_omega]
  exact lambdaSignal_ne_one

end PolyCounterexample.GroupModel
