module

public import PolyCounterexample.Spec.SignRounding
public import PolyCounterexample.Proof.Matrix.FoundationBridge
public import ThomGame.Analysis.MatrixProjectionRankTrace
public import ThomGame.Analysis.MatrixProjectionDistance
public import ThomGame.Analysis.MatrixCheegerSelfAdjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- The scalar sign is an involution. -/
theorem scalarSign_sq (t : ℝ) : scalarSign t ^ 2 = 1 := by
  unfold scalarSign
  split_ifs <;> norm_num

/-- The scalar sign error satisfies its quadratic contraction bound. -/
theorem scalarSign_error {t : ℝ} (ht : |t| ≤ 1) :
    (t-scalarSign t)^2 ≤ 1-|t| := by
  unfold scalarSign
  split_ifs with h
  · rw [abs_of_nonneg h] at ht ⊢
    nlinarith [mul_nonneg h (sub_nonneg.mpr ht)]
  · rw [abs_of_neg (lt_of_not_ge h)] at ht ⊢
    nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ 1+t by linarith)]

/-- The matrix sign of a Hermitian matrix is self-adjoint and involutory. -/
theorem matrixSign_symmetry {d : ℕ} {A : CMatrix d} (hA : Matrix.IsHermitian A) :
    star (matrixSign A) = matrixSign A ∧ matrixSign A*matrixSign A = 1 := by
  refine ⟨IsSelfAdjoint.cfc.star_eq, ?_⟩
  rw [matrixSign, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  have he : (fun t : ℝ => scalarSign t*scalarSign t) = fun _ => 1 := by
    funext t
    simpa only [pow_two] using scalarSign_sq t
  rw [he, cfc_const_one ℝ A hA.isSelfAdjoint]

/-- The matrix sign of a Hermitian matrix has operator norm at most one. -/
theorem matrixSign_norm {d : ℕ} {A : CMatrix d} (hA : Matrix.IsHermitian A) :
    matrixOpNorm (matrixSign A) ≤ 1 := by
  have h := matrixSign_symmetry hA
  let U : UnitaryMatrix d := ⟨matrixSign A, by constructor <;> simpa only [h.1] using h.2⟩
  exact matrixOpNorm_unitary_le U

/-- Each matrix entry is bounded by the operator norm. -/
theorem entry_norm_le_operator {d : ℕ} (A : CMatrix d) (i j : Fin d) :
    ‖A i j‖ ≤ matrixOpNorm A := by
  have he := CStarMatrix.norm_entry_le_norm (M := PolyCounterexample.matrixEquiv d A) (i := i) (j := j)
  rw [PolyCounterexample.matrixEquiv_norm] at he
  exact he

/-- A contraction trace product is bounded by the absolute spectral trace. -/
theorem hermitian_trace_product_le_abs {d : ℕ} {A B : CMatrix d}
    (hA : Matrix.IsHermitian A) (hB : matrixOpNorm B ≤ 1) :
    (τ (A*B)).re ≤ (τ (cfc (fun t : ℝ => |t|) A)).re := by
  let U := hA.eigenvectorUnitary
  let C := matrixUnitaryConjugation U⁻¹ B
  have hC : matrixOpNorm C ≤ 1 := by
    simpa only [C, matrixUnitaryConjugation_matrixOpNorm] using hB
  have he : τ (A*B) = τ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))*C) := by
    conv_lhs => rw [hA.spectral_theorem]
    change τ ((U.val*Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))*star U.val)*B) = _
    rw [mul_assoc, mul_assoc, ThomGame.Analysis.normalizedTrace_mul_comm U.val]
    simp only [C, matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star, mul_assoc]
  rw [he, normalizedTrace_diagonal_mul_real, matrix_cfc_trace hA]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply Finset.sum_le_sum
  intro i _
  have hn : |(C i i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans ((entry_norm_le_operator C i i).trans hC)
  calc
    hA.eigenvalues i*(C i i).re ≤ |hA.eigenvalues i*(C i i).re| := le_abs_self _
    _ = |hA.eigenvalues i| * |(C i i).re| := abs_mul _ _
    _ ≤ |hA.eigenvalues i| := by nlinarith [abs_nonneg (hA.eigenvalues i)]

/-- The squared matrix-sign error is bounded by the absolute-value spectral deficit. -/
theorem matrixSign_error_sq {d : ℕ} [NeZero d] {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (hAnorm : matrixOpNorm A ≤ 1) :
    hsNorm (A-matrixSign A)^2 ≤ 1-(τ (cfc (fun t : ℝ => |t|) A)).re := by
  have he : A-matrixSign A = cfc (fun t : ℝ => t-scalarSign t) A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hA.isSelfAdjoint]
    rfl
  rw [he, matrix_cfc_conjugate hA, matrixUnitaryConjugation_hsNorm, hsNorm_diagonal_real_sq,
    matrix_cfc_trace hA]
  have hs : ∑ i, (hA.eigenvalues i-scalarSign (hA.eigenvalues i))^2 ≤
      ∑ i, (1-|hA.eigenvalues i|) := by
    apply Finset.sum_le_sum
    intro i _
    apply scalarSign_error
    have hid : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
    have hi := norm_apply_le_norm_cfc (fun t : ℝ => t) A (hA.eigenvalues_mem_spectrum_real i)
    rw [hid, Real.norm_eq_abs] at hi
    exact hi.trans hAnorm
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hb := div_le_div_of_nonneg_right hs (Nat.cast_nonneg d)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_div, div_self hd] using hb

end PolyCounterexample.Rounding
