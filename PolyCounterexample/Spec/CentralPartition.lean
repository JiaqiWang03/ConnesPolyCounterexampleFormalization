module

public import PolyCounterexample.Spec.CenterInvariance

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis

/-- Equation (4.8), from the center invariance budget immediately preceding it. -/
def CentralPartitionEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (A B : StarSubalgebra ℂ (CMatrix d))
    (ζ : ℝ), 0 < ζ → ζ < 1 →
    (∀ Z : CMatrix d, Z ∈ starSubalgebraCenter A → matrixOpNorm Z ≤ 1 →
      hsNorm (matrixTraceProjection B Z - matrixTraceProjection (starSubalgebraCenter A) (matrixTraceProjection B Z)) ≤
        ζ^12 / 2^42) →
    ∃ C : StarSubalgebra ℂ (CMatrix d), C ≤ starSubalgebraCenter A ∧
      ∀ Z : CMatrix d, Z ∈ starSubalgebraCenter A → matrixOpNorm Z ≤ 1 →
        hsNorm (matrixTraceProjection B Z - matrixTraceProjection C Z) ≤ 2 * ζ

end PolyCounterexample
