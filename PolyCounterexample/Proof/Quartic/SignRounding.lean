module

public import PolyCounterexample.Proof.Quartic.PolarRounding
public import PolyCounterexample.Proof.Rigidity.SignSpectral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis Rounding
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem scalarSign_distance (t : ℝ) : |t-scalarSign t| = |(|t|-1)| := by
  unfold scalarSign
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),sub_neg_eq_add,
      show -t-1 = -(t+1) by ring,abs_neg]

theorem scalarSign_gram_bounds (t : ℝ) :
    |t-scalarSign t| ≤ |t^2-1| ∧ (t-scalarSign t)^2 ≤ |t^2-1| := by
  have h1 := sqrt_sub_one_abs_le (sq_nonneg t)
  have h2 := sqrt_deviation_square (sq_nonneg t)
  rw [Real.sqrt_sq_eq_abs] at h1 h2
  constructor
  · simpa only [scalarSign_distance] using h1
  · simpa only [← sq_abs (t-scalarSign t),scalarSign_distance,sq_abs] using h2

theorem hsNorm_cfc_le_of_abs_le {d : ℕ} [NeZero d] {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (f g : ℝ → ℝ)
    (hfg : ∀ t, |f t| ≤ |g t|) : hsNorm (cfc f A) ≤ hsNorm (cfc g A) := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
  rw [matrix_cfc_conjugate hA f,matrix_cfc_conjugate hA g,
    matrixUnitaryConjugation_hsNorm,matrixUnitaryConjugation_hsNorm,
    hsNorm_diagonal_real_sq,hsNorm_diagonal_real_sq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact Finset.sum_le_sum (fun i _ => sq_le_sq.mpr (hfg (hA.eigenvalues i)))

/-- Sign rounding at zero is +1. Both estimates hold without an operator-norm
bound on the selfadjoint input. -/
theorem matrixSign_gram_bounds {d : ℕ} [NeZero d] {A : CMatrix d}
    (hA : Matrix.IsHermitian A) :
    hsNorm (A-matrixSign A) ≤ gramDefect A ∧
      schattenFour (A-matrixSign A)^2 ≤ gramDefect A := by
  have he : cfc (fun t : ℝ => t-scalarSign t) A = A-matrixSign A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),cfc_id' ℝ A hA.isSelfAdjoint]
    rfl
  have hg : cfc (fun t : ℝ => t^2-1) A = A^2-1 := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),cfc_pow_id A 2 hA.isSelfAdjoint,
      cfc_const_one ℝ A hA.isSelfAdjoint]
  have hd : hsNorm (A^2-1) = gramDefect A := by
    rw [gramDefect,hA.isSelfAdjoint.star_eq,pow_two,hsNorm_sub_comm]
  constructor
  · have h := hsNorm_cfc_le_of_abs_le hA (fun t => t-scalarSign t)
      (fun t => t^2-1) (fun t => (scalarSign_gram_bounds t).1)
    simpa only [he,hg,hd] using h
  · have h := hsNorm_cfc_le_of_abs_le hA (fun t => (t-scalarSign t)^2)
      (fun t => t^2-1) (fun t => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (scalarSign_gram_bounds t).2)
    rw [cfc_pow (fun t : ℝ => t-scalarSign t) 2 A
      (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint,he,hg,hd] at h
    rw [schattenFour_square,star_sub,hA.isSelfAdjoint.star_eq,
      (matrixSign_symmetry hA).1,← pow_two]
    exact h

end PolyCounterexample.Quartic
