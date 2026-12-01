module

public import PolyCounterexample.Proof.Normalization.AverageEnergy
public import ThomGame.Analysis.MatrixMarkovBimodule
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

theorem conjugationMean_fixed (X : CMatrix d) (hX : ∀ j, Commute (U j).val X) : conjugationMean U X = X := by
  have he (j : Fin m) : matrixUnitaryConjugation (U j) X = X :=
    (commute_unitary_iff_star_right_conjugate (U j).prop).mp (hX j)
  simp only [conjugationMean_apply, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hm, one_smul]

theorem forwardAverage_fixed (X : CMatrix d) (hX : ∀ j, Commute (U j).val X) : forwardAverage U X = X := by
  rw [forwardAverage_apply, conjugationMean_fixed U X hX, ← two_smul ℂ X, smul_smul]
  norm_num

theorem forwardAverage_expectation_right (B : StarSubalgebra ℂ (CMatrix d))
    (hU : ∀ j, (U j).val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)))
    (X : CMatrix d) : forwardAverage U (matrixTraceProjection B X) = matrixTraceProjection B X := by
  apply forwardAverage_fixed
  intro j
  exact ((mem_matrixSubalgebraCommutant_iff B (U j).val).mp (hU j)
    _ (matrixTraceProjection_mem B X)).symm

theorem unitaryConjugation_expectation (B : StarSubalgebra ℂ (CMatrix d)) (W : UnitaryMatrix d)
    (hW : W.val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)))
    (X : CMatrix d) : matrixTraceProjection B (matrixUnitaryConjugation W X) = matrixTraceProjection B X := by
  apply matrixTraceProjection_unique B _ _ (matrixTraceProjection_mem B X)
  intro Z hZ
  rw [mul_sub, normalizedTrace_sub, matrixTraceProjection_pairing B X Z hZ]
  have hc : Commute W.val Z := ((mem_matrixSubalgebraCommutant_iff B W.val).mp hW Z hZ).symm
  have hf : matrixUnitaryConjugation W⁻¹ Z = Z :=
    (commute_unitary_iff_star_right_conjugate W⁻¹.prop).mp (matrixUnitary_inv_commute W hc)
  have hp := matrixUnitaryConjugation_pairing W⁻¹ Z X
  rw [hf, inv_inv] at hp
  exact sub_eq_zero.mpr hp.symm

/-- Conditional expectation onto the commutant is invariant under the forward average. -/
theorem forwardAverage_expectation_left (B : StarSubalgebra ℂ (CMatrix d))
    (hU : ∀ j, (U j).val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)))
    (X : CMatrix d) : matrixTraceProjection B (forwardAverage U X) = matrixTraceProjection B X := by
  rw [forwardAverage_apply, map_smul, map_add, conjugationMean_apply, map_smul, map_sum]
  simp only [fun j => unitaryConjugation_expectation B (U j) (hU j) X]
  have he := conjugationMean_fixed U (matrixTraceProjection B X) (fun j =>
    ((mem_matrixSubalgebraCommutant_iff B (U j).val).mp (hU j) _ (matrixTraceProjection_mem B X)).symm)
  rw [conjugationMean_apply] at he
  have hfix (j : Fin m) : matrixUnitaryConjugation (U j) (matrixTraceProjection B X) = matrixTraceProjection B X :=
    (commute_unitary_iff_star_right_conjugate (U j).prop).mp
      ((mem_matrixSubalgebraCommutant_iff B (U j).val).mp (hU j) _ (matrixTraceProjection_mem B X)).symm
  simp only [hfix] at he
  rw [he, ← two_smul ℂ, smul_smul]
  norm_num

/-- Every forward-average power preserves conditional expectation onto the commutant. -/
theorem forwardAverage_pow_expectation (B : StarSubalgebra ℂ (CMatrix d))
    (hU : ∀ j, (U j).val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)))
    (n : ℕ) (X : CMatrix d) :
    matrixTraceProjection B ((forwardAverage U ^ n) X) = matrixTraceProjection B X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, forwardAverage_expectation_left U B hU, ih]

end PolyCounterexample.Normalization
