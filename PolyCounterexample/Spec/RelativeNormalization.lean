module

public import ThomGame.Analysis.MatrixAnchoredScaleCoordinates
public import ThomGame.Analysis.MatrixThomRetainedScales

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis Matrix

/-- Corollary 4.5. The median is fixed from C and A before choosing U. -/
def ConditionalMedianStability : Prop :=
  ∀ (d : ℕ) [NeZero d] (C A : StarSubalgebra ℂ (CMatrix d))
    (F : MatrixSubalgebraStarBlocks C)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCA : C ≤ A) (U : UnitaryMatrix d),
    (∀ X ∈ C, U.val * X = X * U.val) →
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1/8 → MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν →
    hsNorm (U.valᴴ * matrixAnchoredBoundedScale C A F R hCA * U.val -
      matrixAnchoredBoundedScale C A F R hCA) ≤ 128 * Real.sqrt ν

/-- The maximum in (4.19), using denominator sqrt(d), also on the corrected space. -/
def correctedScaleDeviation {d : ℕ} [NeZero d] {A E C : StarSubalgebra ℂ (CMatrix d)} {ν : ℝ}
    (S : MatrixThomSpectralData A E C ν) (P : MatrixSubalgebraStarBlocks E)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCE : C ≤ E) (F : MatrixSubalgebraStarBlocks C) (s : Fin F.count → ℝ) : ℝ :=
  max (rectHSNorm d
    (matrixBoundedScale (S.retainedSourceScale P) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1))
    (rectHSNorm d
    (matrixBoundedScale (S.retainedTargetScale R) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1))

/-- Corollary 4.6, for the actual spectral correction and its two retained transforms. -/
def RelativeReverseEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (A E C : StarSubalgebra ℂ (CMatrix d)) (ν : ℝ)
    (S : MatrixThomSpectralData A E C ν) (P : MatrixSubalgebraStarBlocks E)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCE : C ≤ E) (F : MatrixSubalgebraStarBlocks C) (s : Fin F.count → ℝ),
    (∀ i, 0 < s i) → 0 ≤ ν → ν ≤ 1/8 → MatrixNearInclusion E A ν →
    ∀ X : CMatrix d, X ∈ A → matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection E X) ≤
        64 * ν + 8 * Real.sqrt (correctedScaleDeviation S P R hCE F s)

end PolyCounterexample
