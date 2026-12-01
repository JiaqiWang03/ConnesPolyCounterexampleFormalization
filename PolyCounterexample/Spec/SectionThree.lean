module

public import PolyCounterexample.Spec.ApproximateCommutants
public import ThomGame.Analysis.MatrixScalarGapPartition

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- `lem:energyiteration`, including the two uniform filtering estimates written
pointwise on operator-norm contractions. -/
def BlueprintEnergyIteration : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)
    (lam r : ℝ), 0 < lam → lam < 1 → 0 ≤ r → MatrixSpectralInput U lam r →
    ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      (∀ n : ℕ,
        let Y := (matrixLazyMarkov U ^ n) X
        let bound := 2 / lam * matrixMarkovEnergy U X + 2 * n * r / lam
        matrixMarkovEnergy U Y ≤ (1 - lam)^n * matrixMarkovEnergy U X + r / lam ∧
        hsNorm X ^ 2 - hsNorm Y ^ 2 ≤ bound ∧ hsNorm (X - Y) ^ 2 ≤ bound) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        let β := Real.sqrt ((1 - lam)^ℓ + r / lam)
        matrixMarkovEnergy U ((matrixLazyMarkov U ^ ℓ) X) ≤ β^2 ∧
        hsNorm ((matrixLazyMarkov U ^ (2 * ℓ)) X - (matrixLazyMarkov U ^ ℓ) X) ≤ ℓ * β)

/-- The tolerance in `eq:reconstructiontolerance`; both exponents are natural. -/
def blueprintReconstructionTolerance (q : ℕ) : ℝ := ((2 : ℝ)^(2^(32 * (q + 20)) : ℕ))⁻¹

/-- `lem:expandingblocks`. Positivity of Φ is positivity in the matrix order. -/
def BlueprintExpandingBlocks : Prop :=
  ∀ (d : ℕ) [NeZero d] (U : Fin 375 → UnitaryMatrix d)
    (t : ℝ), 0 < t → t ≤ ((2 : ℝ)^71)⁻¹ →
    let γ := (2 : ℝ) ^ (-((t^8)⁻¹) : ℝ)
    ∀ Φ : CMatrix d →ₗ[ℂ] CMatrix d, Φ 1 = 1 →
      (∀ X : CMatrix d, 0 ≤ X → 0 ≤ Φ X) →
      (∀ X, normalizedTrace (Φ X) = normalizedTrace X) →
      (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
        hsNorm (X - Φ X) ≤ Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + γ^128 ∧
        Real.sqrt (matrixMarkovEnergy U (Φ X)) ≤ γ^128) →
      ∃ V : Fin (375 + 375) → UnitaryMatrix d,
        Nonempty (MatrixScalarGapPartition V ((2 : ℝ)^44)⁻¹) ∧
        (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ 2^83 * t^4

/-- `thm:interface` (also `cor:interface`), for all precisions in the revised manuscript. -/
def BlueprintCommutantReconstruction : Prop :=
  ∀ (q d : ℕ) [NeZero d], 1 ≤ q → ∀ (U : Fin 375 → UnitaryMatrix d)
    (ε : ℝ), 0 ≤ ε → ε ≤ blueprintReconstructionTolerance q →
    MatrixSpectralInput U (1 / 96) (2^80 * ε) →
    ∃ A : StarSubalgebra ℂ (CMatrix d),
      (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
        hsNorm (X - matrixTraceProjection A X) ≤
          Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + 3 * ((2 : ℝ)^q)⁻¹) ∧
      (∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 → ∀ j,
        hsNorm ((U j).val * a - a * (U j).val) ≤ 6 * Real.sqrt 375 * ((2 : ℝ)^q)⁻¹)

end PolyCounterexample
