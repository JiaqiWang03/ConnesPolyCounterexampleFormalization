module

public import PolyCounterexample.Spec.CenterInvariance

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

namespace NormalizationParameters

/-- The spectral lower bound used in Theorem 4.7. -/
def k : ℝ := (2^9)⁻¹

/-- The filtering and approximate-commutant tolerance. -/
def epsilon : ℝ := (2^1664)⁻¹

/-- The reverse near-inclusion tolerance used as input. -/
def eta : ℝ := (2^1642)⁻¹

/-- The central-partition tolerance. -/
def zeta : ℝ := (2^128)⁻¹

/-- The center-invariance budget feeding the partition lemma. -/
def partitionBudget : ℝ := zeta^12 / 2^42

/-- The mixing time used in the normalization argument. -/
def averagingTime : ℕ := 2^22

/-- The intermediate relative-correction tolerance. -/
def nu : ℝ := 256 * zeta

/-- The final reverse near-inclusion tolerance. -/
def output : ℝ := (2^20)⁻¹

end NormalizationParameters

/-- Theorem 4.7: the specified near inclusions are reversed with error 2^(-20). -/
def QuantitativeNormalization : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (A B : StarSubalgebra ℂ (CMatrix d))
    (V : Fin m → UnitaryMatrix d),
    (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤
        (Real.sqrt NormalizationParameters.k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + NormalizationParameters.epsilon) →
    (∀ b : CMatrix d, b ∈ B → matrixOpNorm b ≤ 1 → ∀ j,
      hsNorm ((V j).val * b - b * (V j).val) ≤ NormalizationParameters.epsilon) →
    (∀ j, ConjugateNearInclusion A (V j)⁻¹ NormalizationParameters.eta) →
    ∀ j, ConjugateNearInclusion A (V j) NormalizationParameters.output

end PolyCounterexample
