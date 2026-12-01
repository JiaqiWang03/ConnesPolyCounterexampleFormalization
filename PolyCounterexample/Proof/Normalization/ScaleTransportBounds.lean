module

public import ThomGame.Analysis.MatrixThomBoundedScaleStableBounds
public import ThomGame.Analysis.MatrixThomRetainedScaleBounds
public import ThomGame.Analysis.MatrixThomOrderedTransport
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {A E C : StarSubalgebra ℂ (CMatrix d)} {ν : ℝ}
    (S : MatrixThomSpectralData A E C ν)
    (P : MatrixSubalgebraStarBlocks E)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCE : C ≤ E) (F : MatrixSubalgebraStarBlocks C)
    (s : Fin F.count → ℝ) (hs : ∀ i, 0 < s i)

include hs in
/-- Bound transport from the original source scale to its retained stable scale. -/
theorem source_scale_transport_bound (hν : 0 ≤ ν) (hEA : MatrixNearInclusion E A ν) :
    rectHSNorm d (matrixFrameLift S.stableSourceFrame
      (matrixBoundedScale (matrixSubalgebraScale E P) (matrixStarBlockScalar C F s)) -
      matrixFrameLift S.stableTargetFrame
      (matrixBoundedScale (S.retainedSourceScale P) (S.commonPositiveScalar hCE F s))) ≤ 17 * ν := by
  have hb := S.sourceBoundedScale_stable_bound P hCE F s hs hν hEA
  have he := matrixThom_retainedSourceScale_error S P hCE F s hs hν hEA
  have hn : rectHSNorm d
      (matrixBoundedScale (S.retainedSourceScale P) (S.commonPositiveScalar hCE F s) -
        matrixBoundedScale (S.rawSourceScale P) (S.commonPositiveScalar hCE F s)) ≤ 5 * ν := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    nlinarith [sq_nonneg ν]
  have htwo : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm := mul_le_mul_of_nonneg_right htwo hν
  linarith

include hs in
/-- Bound transport from the complementary target scale to its retained stable scale. -/
theorem target_scale_transport_bound (hCA : C ≤ A) (hν : 0 ≤ ν) :
    rectHSNorm d (matrixFrameLift S.stableSourceFrame
      (matrixBoundedScale (matrixSubalgebraComplementaryScale A R) (matrixStarBlockScalar C F s)) -
      matrixFrameLift S.stableTargetFrame
      (matrixBoundedScale (S.retainedTargetScale R) (S.commonPositiveScalar hCE F s))) ≤ 9 * ν := by
  have hb := S.targetBoundedScale_stable_bound R hCE F s hs hCA hν
  have he := matrixThom_retainedTargetScale_error S R hCE F s hs
  have hn : rectHSNorm d
      (matrixBoundedScale (S.rawTargetScale R) (S.commonPositiveScalar hCE F s) -
        matrixBoundedScale (S.retainedTargetScale R) (S.commonPositiveScalar hCE F s)) ≤ 3 * ν := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    nlinarith [sq_nonneg ν]
  have htwo : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm := mul_le_mul_of_nonneg_right htwo hν
  linarith

end PolyCounterexample.Normalization
