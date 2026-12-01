module

public import PolyCounterexample.Proof.Spectral.ProjectionImprovement
public import ThomGame.Analysis.MatrixMarkovCompletelyPositive
public import ThomGame.Analysis.MatrixChannelEnergySeminorm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

theorem matrixMarkovEnergy_eq_channel (X : CMatrix d) :
    matrixMarkovEnergy U X = matrixChannelEnergy (matrixLazyMarkov U) X := by
  change (normalizedTrace (star X * (X - matrixLazyMarkov U X))).re = _
  rw [mul_sub, normalizedTrace_sub, Complex.sub_re, normalizedTrace_gram, Complex.ofReal_re]
  rfl

theorem markov_energy_sqrt_add_le (X Y : CMatrix d) :
    Real.sqrt (matrixMarkovEnergy U (X + Y)) ≤
      Real.sqrt (matrixMarkovEnergy U X) + Real.sqrt (matrixMarkovEnergy U Y) := by
  simp only [matrixMarkovEnergy_eq_channel]
  exact matrixUCP_energy_sqrt_add_le (matrixLazyMarkovCP U)
    (matrixLazyMarkov_one U) (matrixLazyMarkov_trace U) X Y

theorem markov_energy_sqrt_le (X : CMatrix d) :
    Real.sqrt (matrixMarkovEnergy U X) ≤ hsNorm X := by
  rw [matrixMarkovEnergy_eq_coordinate]
  exact matrixCoordinateEnergy_sqrt_le_hsNorm U X

theorem markov_energy_sqrt_perturb (X Y : CMatrix d) :
    Real.sqrt (matrixMarkovEnergy U X) ≤ Real.sqrt (matrixMarkovEnergy U Y) + hsNorm (X - Y) := by
  have h := markov_energy_sqrt_add_le U Y (X - Y)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_right (markov_energy_sqrt_le U (X - Y)) _)

/-- Bound each generator commutator by the square root of the Markov energy. -/
theorem commutator_le_sqrt_energy (X : CMatrix d) (j : Fin m) :
    hsNorm ((U j).val * X - X * (U j).val) ≤
      2 * Real.sqrt (m : ℝ) * Real.sqrt (matrixMarkovEnergy U X) := by
  classical
  have hs : hsNorm ((U j).val * X - X * (U j).val)^2 ≤
      ∑ k, hsNorm ((U k).val * X - X * (U k).val)^2 :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin m => hsNorm ((U k).val * X - X * (U k).val)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hw : 4 * (m : ℝ) * lazyMarkovWeight m = 1 := by
    have h := lazyMarkovWeight_mul_card (h := m)
    nlinarith
  have he : hsNorm ((U j).val * X - X * (U j).val)^2 ≤
      4 * (m : ℝ) * matrixMarkovEnergy U X := by
    rw [matrixMarkovEnergy_eq_coordinate, matrixCoordinateEnergy, ← mul_assoc, hw, one_mul]
    exact hs
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    Real.sq_sqrt (by rw [matrixMarkovEnergy_eq_coordinate]; exact matrixCoordinateEnergy_nonneg U X)]
  nlinarith

end PolyCounterexample.Spectral
