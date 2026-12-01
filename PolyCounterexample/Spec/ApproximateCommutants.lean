module

public import PolyCounterexample.Spec.Filtering
public import ThomGame.Analysis.MatrixTraceProjection

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

namespace CommutantParameters

/-- The reconstruction tolerance `ζ^8 / 2^96`. -/
def theta (ζ : ℝ) : ℝ := ζ^8 / 2^96

/-- The filtering tolerance obtained by specializing `theta` to `ζ`. -/
def epsilon (m : ℕ) (lam C ζ : ℝ) : ℝ :=
  FilteringParameters.epsilon m lam C (theta ζ)

end CommutantParameters

/-- Theorem 3.7 with the tolerance prescribed by (3.14)–(3.15).
The expectation is the trace orthogonal projection onto the actual algebra. -/
def ApproximateCommutants : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)
    (lam C ζ ε : ℝ), 0 < lam → lam < 1 → 0 ≤ C → 0 < ζ → ζ < 1 →
    0 ≤ ε → ε ≤ CommutantParameters.epsilon m lam C ζ →
    MatrixSpectralInput U lam (C * ε) →
    ∃ A : StarSubalgebra ℂ (CMatrix d),
      (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
        hsNorm (X - matrixTraceProjection A X) ≤
          Real.sqrt (2 / lam) * Real.sqrt (matrixMarkovEnergy U X) + 3 * ζ) ∧
      (∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 → ∀ j,
        hsNorm ((U j).val * a - a * (U j).val) ≤ 6 * Real.sqrt (m : ℝ) * ζ)

end PolyCounterexample
