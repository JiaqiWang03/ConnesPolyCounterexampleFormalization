module

public import PolyCounterexample.Spec.FiniteMixing
public import PolyCounterexample.Proof.Normalization.UnitaryCorrection
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
public import ThomGame.Analysis.MatrixMarkovPerturbation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

theorem conjugationMean_apply (X : CMatrix d) :
    conjugationMean U X = (((m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, matrixUnitaryConjugation (U j) X := by
  simp only [conjugationMean, LinearMap.smul_apply, LinearMap.sum_apply]

theorem forwardAverage_apply (X : CMatrix d) :
    forwardAverage U X = (1 / 2 : ℂ) • (X + conjugationMean U X) := rfl

theorem conjugationMean_opNorm_le (X : CMatrix d) : matrixOpNorm (conjugationMean U X) ≤ matrixOpNorm X := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [conjugationMean_apply, matrixOpNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hs : matrixOpNorm (∑ j, matrixUnitaryConjugation (U j) X) ≤ (m : ℝ) * matrixOpNorm X := by
    calc
      _ ≤ ∑ j, matrixOpNorm (matrixUnitaryConjugation (U j) X) := norm_sum_le _ _
      _ = _ := by simp only [matrixUnitaryConjugation_matrixOpNorm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    (inv_mul_cancel_left₀ hm _)

theorem conjugationMean_hsNorm_le (X : CMatrix d) : hsNorm (conjugationMean U X) ≤ hsNorm X := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [conjugationMean_apply, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hs : hsNorm (∑ j, matrixUnitaryConjugation (U j) X) ≤ (m : ℝ) * hsNorm X := by
    simpa only [matrixUnitaryConjugation_hsNorm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using
      (hsNorm_finset_sum_le Finset.univ (fun j => matrixUnitaryConjugation (U j) X))
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    (inv_mul_cancel_left₀ hm _)

theorem forwardAverage_opNorm_le (X : CMatrix d) : matrixOpNorm (forwardAverage U X) ≤ matrixOpNorm X := by
  rw [forwardAverage_apply, matrixOpNorm_smul]
  rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have h := (matrixOpNorm_add_le X (conjugationMean U X)).trans
    (add_le_add le_rfl (conjugationMean_opNorm_le U X))
  linarith

theorem forwardAverage_hsNorm_le (X : CMatrix d) : hsNorm (forwardAverage U X) ≤ hsNorm X := by
  rw [forwardAverage_apply, hsNorm_smul]
  rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have h := (hsNorm_add_le X (conjugationMean U X)).trans
    (add_le_add le_rfl (conjugationMean_hsNorm_le U X))
  linarith

theorem forwardAverage_pow_opNorm_le (n : ℕ) (X : CMatrix d) :
    matrixOpNorm ((forwardAverage U ^ n) X) ≤ matrixOpNorm X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (forwardAverage_opNorm_le U _).trans ih

theorem forwardAverage_pow_hsNorm_le (n : ℕ) (X : CMatrix d) :
    hsNorm ((forwardAverage U ^ n) X) ≤ hsNorm X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (forwardAverage_hsNorm_le U _).trans ih

theorem forwardAverage_step_perturb (V : Fin m → UnitaryMatrix d) {c : ℝ}
    (hUV : ∀ j, hsNorm ((U j).val - (V j).val) ≤ c) (X : CMatrix d) :
    hsNorm (forwardAverage U X - forwardAverage V X) ≤ c * matrixOpNorm X := by
  have he : forwardAverage U X - forwardAverage V X =
      (1 / 2 : ℂ) • (((((m : ℝ)⁻¹ : ℝ) : ℂ)) •
        ∑ j, (matrixUnitaryConjugation (U j) X - matrixUnitaryConjugation (V j) X)) := by
    rw [forwardAverage_apply, forwardAverage_apply, ← smul_sub, add_sub_add_left_eq_sub,
      conjugationMean_apply, conjugationMean_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  have hs : hsNorm (∑ j, (matrixUnitaryConjugation (U j) X - matrixUnitaryConjugation (V j) X)) ≤
      (m : ℝ) * (2 * c * matrixOpNorm X) := by
    calc
      _ ≤ ∑ j, hsNorm (matrixUnitaryConjugation (U j) X - matrixUnitaryConjugation (V j) X) := hsNorm_finset_sum_le _ _
      _ ≤ ∑ _j : Fin m, 2 * c * matrixOpNorm X := by
        apply Finset.sum_le_sum
        intro j _
        exact (matrixUnitaryConjugation_sub_le (U j) (V j) X).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hUV j) (by norm_num)) (norm_nonneg X))
      _ = _ := by simp
  rw [he, hsNorm_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / 2 * (m : ℝ)⁻¹)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  calc
    _ = (1 / 2 * (m : ℝ)⁻¹) * hsNorm _ := by ring
    _ ≤ _ := ht
    _ = _ := by field_simp

/-- Perturbing the unitary tuple perturbs each average power at most linearly in the exponent. -/
theorem forwardAverage_power_perturb (V : Fin m → UnitaryMatrix d) {c : ℝ} (hc : 0 ≤ c)
    (hUV : ∀ j, hsNorm ((U j).val - (V j).val) ≤ c) (n : ℕ) (X : CMatrix d) :
    hsNorm ((forwardAverage U ^ n) X - (forwardAverage V ^ n) X) ≤ (n : ℝ) * c * matrixOpNorm X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (forwardAverage U ^ (n + 1)) X - (forwardAverage V ^ (n + 1)) X =
        forwardAverage U ((forwardAverage U ^ n) X - (forwardAverage V ^ n) X) +
        (forwardAverage U ((forwardAverage V ^ n) X) - forwardAverage V ((forwardAverage V ^ n) X)) := by
      simp only [pow_succ', Module.End.mul_apply, map_sub]
      abel
    rw [he]
    have htri := (hsNorm_add_le
      (forwardAverage U ((forwardAverage U ^ n) X - (forwardAverage V ^ n) X))
      (forwardAverage U ((forwardAverage V ^ n) X) - forwardAverage V ((forwardAverage V ^ n) X))).trans
      (add_le_add ((forwardAverage_hsNorm_le U _).trans ih)
        (forwardAverage_step_perturb U V hUV ((forwardAverage V ^ n) X)))
    have hp := mul_le_mul_of_nonneg_left (forwardAverage_pow_opNorm_le V n X) hc
    push_cast
    linarith

end PolyCounterexample.Normalization
