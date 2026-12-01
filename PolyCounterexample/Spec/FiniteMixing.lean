module

public import PolyCounterexample.Spec.Filtering
public import ThomGame.Analysis.MatrixMixedNorm
public import ThomGame.Analysis.MatrixTraceProjection

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator

/-- The uniform average of conjugations by the given unitary tuple. -/
def conjugationMean {d m : ℕ} (U : Fin m → UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  (((m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, matrixUnitaryConjugation (U j)

/-- The forward average S of Lemma 4.2; the inverse tuple gives its trace adjoint. -/
def forwardAverage {d m : ℕ} (U : Fin m → UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  (1 / 2 : ℂ) • (LinearMap.id + conjugationMean U)

/-- The n/2 exponent is expressed as the square root of an integer power. -/
def finiteMixingError (k ε : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 - k / 2)^n) + Real.sqrt 2 * ((n : ℝ) + 1 + Real.sqrt (2 / k)) * ε

/-- Lemma 4.2: uniform mixing bounds for the forward and inverse averages. -/
def FiniteMixingEstimate : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (B : StarSubalgebra ℂ (CMatrix d))
    (V : Fin m → UnitaryMatrix d) (k ε : ℝ), 0 < k → k ≤ 1 → 0 ≤ ε →
    (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤ (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + ε) →
    (∀ b : CMatrix d, b ∈ B → matrixOpNorm b ≤ 1 → ∀ j,
      hsNorm ((V j).val * b - b * (V j).val) ≤ ε) →
    ∀ n : ℕ, 1 ≤ n →
      matrixMixedNorm (forwardAverage V ^ n - matrixTraceProjection B) ≤ finiteMixingError k ε n ∧
      matrixMixedNorm (forwardAverage (fun j => (V j)⁻¹) ^ n - matrixTraceProjection B) ≤ finiteMixingError k ε n

end PolyCounterexample
