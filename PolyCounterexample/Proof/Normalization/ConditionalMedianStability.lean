module

public import PolyCounterexample.Proof.Normalization.OrderedScaleDistance
public import ThomGame.Analysis.MatrixAnchoredScaleCoordinates
public import ThomGame.Analysis.MatrixThomBoundedScaleOrder
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d]

/-- Corollary 4.5, for the actual conditional median chosen before the unitary. -/
theorem conditional_median_stability (C A : StarSubalgebra ℂ (CMatrix d))
    (F : MatrixSubalgebraStarBlocks C)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCA : C ≤ A) (U : UnitaryMatrix d)
    (hUC : ∀ X ∈ C, U.val * X = X * U.val)
    {ν : ℝ} (hν : 0 ≤ ν) (hν₁ : ν ≤ 1/8)
    (hEA : MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν) :
    hsNorm (U.valᴴ * matrixAnchoredBoundedScale C A F R hCA * U.val -
      matrixAnchoredBoundedScale C A F R hCA) ≤ 128 * Real.sqrt ν := by
  let E := matrixUnitaryPullbackAlgebra A U
  let P := matrixUnitaryPullbackBlocks A U (matrixSubalgebraComplementaryBlocks A R)
  let s := matrixAnchoredScaleCoefficients C A F R hCA
  have hs : ∀ i, 0 < s i := matrixAnchoredScaleCoefficients_pos C A F R hCA
  have hCE : C ≤ E := matrixUnitaryPullback_contains_common A U C hCA hUC
  obtain ⟨S⟩ := exists_matrixThomSpectralData A E C hCA hCE hν hEA
  have horder := matrixThom_boundedScale_order S P R hCE F s hs
  have hsource := source_scale_transport_bound S P hCE F s hs hν hEA
  have htarget := target_scale_transport_bound S R hCE F s hs hCA hν
  have hconj := matrixAnchoredBoundedScale_pullback C A F R hCA U hUC
  change matrixBoundedScale (matrixSubalgebraScale E P) (matrixStarBlockScalar C F s) = _ at hconj
  rw [hconj] at hsource
  have hratio : (S.stableDim : ℝ) / d ≤ 4 := by
    have hr := (abs_le.mp S.stableDim_ratio_bound).2
    nlinarith
  apply ordered_scale_distance S.stableSourceFrame S.stableTargetFrame
    S.stableSourceFrame_initial S.stableTargetFrame_initial S.le_stableDim hratio
    _ _ _ _ horder.1.posSemidef.nonneg horder.2.1
    (sub_nonneg.mp horder.2.2.posSemidef.nonneg) _ hν (by linarith) hsource htarget
  have hu : U.val * U.valᴴ = 1 := U.prop.2
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rfl

end PolyCounterexample.Normalization
