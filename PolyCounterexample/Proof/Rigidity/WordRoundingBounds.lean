module

public import PolyCounterexample.Proof.Rigidity.SignSpectral
public import ThomGame.Analysis.MatrixChannelEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace

variable {d N : ℕ}

/-- The empty word evaluates to the identity matrix. -/
theorem evalWord_nil (A : Fin N → CMatrix d) : evalWord A [] = 1 := rfl

/-- Evaluation of a cons word multiplies its first matrix on the left. -/
theorem evalWord_cons (A : Fin N → CMatrix d) (j : Fin N) (w : List (Fin N)) :
    evalWord A (j::w) = A j*evalWord A w := rfl

/-- Word evaluation turns concatenation into matrix multiplication. -/
theorem evalWord_append (A : Fin N → CMatrix d) (u v : List (Fin N)) :
    evalWord A (u++v) = evalWord A u*evalWord A v := by simp [evalWord]

/-- A word in operator contractions is again an operator contraction. -/
theorem evalWord_contraction (A : Fin N → CMatrix d) (hA : ∀ j, matrixOpNorm (A j) ≤ 1)
    (w : List (Fin N)) : matrixOpNorm (evalWord A w) ≤ 1 := by
  induction w with
  | nil => exact matrixOpNorm_one_le
  | cons j w ih =>
    rw [evalWord_cons]
    exact (matrixOpNorm_mul_le _ _).trans ((mul_le_mul (hA j) ih (matrixOpNorm_nonneg _) zero_le_one).trans_eq (by norm_num))

/-- Entrywise Hilbert--Schmidt perturbations add along a word. -/
theorem evalWord_perturb (A B : Fin N → CMatrix d)
    (hA : ∀ j, matrixOpNorm (A j) ≤ 1) (hB : ∀ j, matrixOpNorm (B j) ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (hdist : ∀ j, hsNorm (A j-B j) ≤ η)
    (w : List (Fin N)) : hsNorm (evalWord A w-evalWord B w) ≤ w.length*η := by
  induction w with
  | nil => simp [evalWord, hsNorm_zero]
  | cons j w ih =>
    rw [evalWord_cons, evalWord_cons]
    have he : A j*evalWord A w-B j*evalWord B w =
        (A j-B j)*evalWord A w+B j*(evalWord A w-evalWord B w) := by noncomm_ring
    rw [he]
    have h1 : hsNorm ((A j-B j)*evalWord A w) ≤ η :=
      (hsNorm_mul_le_right _ _).trans ((mul_le_mul (hdist j) (evalWord_contraction A hA w)
        (matrixOpNorm_nonneg _) hη).trans_eq (mul_one η))
    have h2 : hsNorm (B j*(evalWord A w-evalWord B w)) ≤ w.length*η :=
      (hsNorm_mul_le_left _ _).trans ((mul_le_mul (hB j) ih (hsNorm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have ht := hsNorm_add_le ((A j-B j)*evalWord A w) (B j*(evalWord A w-evalWord B w))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

variable [NeZero d]

/-- Every contraction word has nonnegative penalty. -/
theorem wordPenalty_nonneg {B : CMatrix d} (hB : matrixOpNorm B ≤ 1) : 0 ≤ wordPenalty B := by
  have he := (Complex.re_le_norm (τ B)).trans ((norm_normalizedTrace_le_matrixOpNorm B).trans hB)
  unfold wordPenalty
  linarith

/-- The squared relation residual is bounded by the word penalty. -/
theorem residual_sq_le_penalty {B : CMatrix d} (hB : matrixOpNorm B ≤ 1) :
    hsNorm (1-B)^2 ≤ wordPenalty B := by
  rw [hsNorm_sub_sq, hsNorm_one, star_one, one_mul]
  have he := (hsNorm_le_matrixOpNorm B).trans hB
  have hn := hsNorm_nonneg B
  unfold wordPenalty
  nlinarith

/-- A word penalty bounds the sign error of every generator occurring in that word. -/
theorem member_sign_error_sq (A : Fin N → CMatrix d)
    (hA : ∀ j, Matrix.IsHermitian (A j)) (hAnorm : ∀ j, matrixOpNorm (A j) ≤ 1)
    (w : List (Fin N)) (j : Fin N) (hj : j ∈ w) :
    hsNorm (A j-matrixSign (A j))^2 ≤ wordPenalty (evalWord A w)/2 := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hj
  have he : τ (evalWord A (u++j::v)) = τ (A j*(evalWord A v*evalWord A u)) := by
    rw [evalWord_append, evalWord_cons, ThomGame.Analysis.normalizedTrace_mul_comm]
    rw [mul_assoc]
  have hnorm : matrixOpNorm (evalWord A v*evalWord A u) ≤ 1 :=
    (matrixOpNorm_mul_le _ _).trans ((mul_le_mul (evalWord_contraction A hAnorm v)
      (evalWord_contraction A hAnorm u) (matrixOpNorm_nonneg _) zero_le_one).trans_eq (by norm_num))
  have ht := hermitian_trace_product_le_abs (hA j) hnorm
  have hs := matrixSign_error_sq (hA j) (hAnorm j)
  unfold wordPenalty
  rw [he]
  linarith

end PolyCounterexample.Rounding
