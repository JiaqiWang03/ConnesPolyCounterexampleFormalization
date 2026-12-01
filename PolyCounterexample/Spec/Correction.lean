module

public import PolyCounterexample.Spec.Filtering
public import ThomGame.Analysis.MatrixScalarMixingError

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped BigOperators CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Theorem 3.5. The block partition is finite and nonzero, the scalar
gap is the specified c, and F0 is the actual corrected Markov power. -/
def SpectralCorrectionEstimate : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)
    (lam C theta ε : ℝ), 0 < lam → lam < 1 → 0 ≤ C → 0 < theta → theta < 1 →
    0 ≤ ε → ε ≤ FilteringParameters.epsilon m lam C theta → MatrixSpectralInput U lam (C * ε) →
    (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - (matrixLazyMarkov U ^ FilteringParameters.L m lam theta) X) ≤
        (Real.sqrt (FilteringParameters.kappa lam))⁻¹ * Real.sqrt (matrixMarkovEnergy U X) + theta ∧
      Real.sqrt (matrixMarkovEnergy U ((matrixLazyMarkov U ^ FilteringParameters.L m lam theta) X)) ≤ theta) ∧
    ∃ V : Fin (m + m) → UnitaryMatrix d,
    ∃ Q : MatrixScalarGapPartition V (FilteringParameters.c lam),
    ∃ F0 : CMatrix d →CP CMatrix d,
      (∀ i, Q.E i ≠ 0) ∧
      (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ theta^2 ∧
      F0.toLinearMap = matrixLazyMarkov V ^ FilteringParameters.N lam theta ∧
      F0 1 = 1 ∧
      (∀ X, normalizedTrace (F0 X) = normalizedTrace X) ∧
      (∀ X Y, normalizedTrace (star (F0 X) * Y) = normalizedTrace (star X * F0 Y)) ∧
      (∀ i j X, F0 (Q.E i * X * Q.E j) = Q.E i * F0 X * Q.E j) ∧
      matrixMixedNorm (F0.toLinearMap.comp F0.toLinearMap - F0.toLinearMap) ≤ theta ∧
      matrixMixedNorm (F0.toLinearMap - matrixLazyMarkov U ^ FilteringParameters.L m lam theta) ≤ theta ∧
      matrixScalarMixingError Q.E F0.toLinearMap ≤ theta

end PolyCounterexample
