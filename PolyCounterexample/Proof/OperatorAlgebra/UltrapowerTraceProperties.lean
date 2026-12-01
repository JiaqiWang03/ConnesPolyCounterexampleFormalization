module

public import PolyCounterexample.Proof.OperatorAlgebra.UltrapowerTrace
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TracialUltrapower

open GroupModel Filter
open scoped Topology BoundedContinuousFunction
variable {G : Type*} [Group G] (U : Ultrafilter ℕ)

/-- The quotient trace of the identity is one. -/
theorem trace_one : trace (G := G) U 1 = 1 := by
  have h := trace_quotientMap_tendsto (G := G) U 1
  change Tendsto (fun n => factorTrace ((1 : BoundedSequence G) n)) (U : Filter ℕ) (𝓝 (trace (G := G) U 1)) at h
  have he (n : ℕ) : factorTrace ((1 : BoundedSequence G) n) = 1 := regularTrace_one
  simp_rw [he] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

/-- The intrinsic factor trace commutes with the adjoint. -/
theorem factorTrace_star (x : FactorAlgebra G) : factorTrace (star x) = star (factorTrace x) :=
  regularTrace_star _

/-- The quotient trace commutes with the adjoint. -/
theorem trace_star (x : Algebra (G := G) U) : trace (G := G) U (star x) = star (trace (G := G) U x) := by
  obtain ⟨s,rfl⟩ := quotientMap_surjective (G := G) U x
  change trace (G := G) U (quotientMap (G := G) U (star s)) = star (trace (G := G) U (quotientMap (G := G) U s))
  apply tendsto_nhds_unique (trace_quotientMap_tendsto (G := G) U (star s))
  simpa only [BoundedContinuousFunction.star_apply,factorTrace_star] using
    (trace_quotientMap_tendsto (G := G) U s).star

set_option maxHeartbeats 800000 in
/-- The quotient trace is tracial. -/
theorem trace_mul_comm (x y : Algebra (G := G) U) : trace (G := G) U (x*y) = trace (G := G) U (y*x) := by
  obtain ⟨s,rfl⟩ := quotientMap_surjective (G := G) U x
  obtain ⟨t,rfl⟩ := quotientMap_surjective (G := G) U y
  change trace (G := G) U (quotientMap (G := G) U (s*t)) = trace (G := G) U (quotientMap (G := G) U (t*s))
  have he (n : ℕ) : factorTrace ((s*t) n) = factorTrace ((t*s) n) :=
    groupVonNeumann_trace_commute (s n).property (t n).property
  apply tendsto_nhds_unique (trace_quotientMap_tendsto (G := G) U (s*t))
  exact (trace_quotientMap_tendsto (G := G) U (t*s)).congr'
    (Eventually.of_forall (fun n => (he n).symm))

/-- The quotient trace is positive on elements of the form `star x * x`. -/
theorem trace_positive (x : Algebra (G := G) U) : 0 ≤ (trace (G := G) U (star x*x)).re := by
  obtain ⟨s,rfl⟩ := quotientMap_surjective (G := G) U x
  change 0 ≤ (trace (G := G) U (quotientMap (G := G) U (star s*s))).re
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (trace_quotientMap_tendsto (G := G) U (star s*s)))
  exact Eventually.of_forall (fun n => regularTrace_positive ((s n : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G))

/-- The quotient trace is faithful. -/
theorem trace_faithful (x : Algebra (G := G) U) (hx : trace (G := G) U (star x*x) = 0) : x = 0 := by
  obtain ⟨s,rfl⟩ := quotientMap_surjective (G := G) U x
  change trace (G := G) U (quotientMap (G := G) U (star s*s)) = 0 at hx
  have ht := trace_quotientMap_tendsto (G := G) U (star s*s)
  rw [hx] at ht
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have hs := (Real.continuous_sqrt.tendsto _).comp hr
  have he (n : ℕ) : Real.sqrt (factorTrace ((star s*s) n)).re = factorTwoNorm (s n) := by
    change Real.sqrt (regularTrace (star ((s n : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G)*
      ((s n : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G))).re = _
    rw [regularTrace_square,Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hn : NullSequence U s := by
    unfold NullSequence
    simpa only [Function.comp_def,he,Complex.zero_re,Real.sqrt_zero] using hs
  have hq := (quotientMap_eq_iff (G := G) U s 0).mpr (by simpa using hn)
  simpa only [map_zero] using hq

/-- The trace-null ideal is closed in the uniform norm topology on bounded sequences. -/
theorem nullIdeal_isClosed : IsClosed (nullIdeal (G := G) U : Set (BoundedSequence G)) := by
  have hl (n : ℕ) : LipschitzWith 1 (fun s : BoundedSequence G => factorTwoNorm (s n)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    have hb := (factorTwoNorm_le_norm ((s-t) n)).trans ((s-t).norm_coe_le_norm n)
    exact (abs_norm_sub_norm_le
      (((s n : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1))
      (((t n : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1))).trans hb
  rw [nullIdeal,TwoSidedIdeal.coe_mk']
  change IsClosed {s : BoundedSequence G | Tendsto (fun n => factorTwoNorm (s n)) (U : Filter ℕ) (𝓝 0)}
  exact (LipschitzWith.uniformEquicontinuous _ 1 hl).equicontinuous.isClosed_setOfPred_tendsto continuous_const

end PolyCounterexample.TracialUltrapower
