module

public import PolyCounterexample.Proof.Algebra.RationalEvaluation
public import PolyCounterexample.Proof.Algebra.CoefficientNorm
public import PolyCounterexample.Spec.MultiDegree
public import ThomGame.Analysis.MatrixOperatorBounds
public import ThomGame.Analysis.MatrixMarkovPerturbation
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
variable {n d : ℕ}

private theorem matrix_list_prod_contraction (xs : Fin n → CMatrix d)
    (hx : ∀ i, matrixOpNorm (xs i) ≤ 1) (w : List (Fin n)) :
    matrixOpNorm ((w.map xs).prod) ≤ 1 := by
  induction w with
  | nil => exact matrixOpNorm_one_le
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (matrixOpNorm_mul_le _ _).trans
      (by simpa using mul_le_mul (hx i) ih (matrixOpNorm_nonneg _) (by norm_num : (0:ℝ) ≤ 1))

/-- Bounds the displacement of an evaluated word by the sum of letter displacements. -/
theorem matrix_word_displacement (xs ys : Fin n → CMatrix d)
    (hx : ∀ i, matrixOpNorm (xs i) ≤ 1) (hy : ∀ i, matrixOpNorm (ys i) ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hxy : ∀ i, hsNorm (xs i-ys i) ≤ ε) (w : MultiWord n) :
    hsNorm (FreeMonoid.lift xs w-FreeMonoid.lift ys w) ≤ w.length*ε := by
  rw [FreeMonoid.lift_apply,FreeMonoid.lift_apply]
  change hsNorm ((List.map xs w).prod-(List.map ys w).prod) ≤ (List.length w:ℝ)*ε
  induction w using List.rec with
  | nil => simp only [List.map_nil,List.prod_nil,sub_self,hsNorm_zero,List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons i w ih =>
    have he : xs i*(w.map xs).prod-ys i*(w.map ys).prod =
        (xs i-ys i)*(w.map xs).prod+ys i*((w.map xs).prod-(w.map ys).prod) := by noncomm_ring
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [he]
    have h1 : hsNorm ((xs i-ys i)*(w.map xs).prod) ≤ ε :=
      (hsNorm_mul_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        (matrix_list_prod_contraction xs hx w) (hsNorm_nonneg _)).trans (by simpa using hxy i))
    have h2 : hsNorm (ys i*((w.map xs).prod-(w.map ys).prod)) ≤ (w.length:ℝ)*ε :=
      (hsNorm_mul_le_left _ _).trans ((mul_le_mul_of_nonneg_right (hy i) (hsNorm_nonneg _)).trans (by simpa using ih))
    exact (hsNorm_add_le _ _).trans (by linarith)

/-- Rational scalar multiplication scales the Hilbert-Schmidt norm by the absolute scalar value. -/
theorem hsNorm_rat_smul (c : ℚ) (A : CMatrix d) : hsNorm (c • A) = ‖c‖*hsNorm A := by
  rw [← Rat.cast_smul_eq_qsmul ℂ,hsNorm_smul]
  congr 1
  rw [← Rat.norm_cast_real,← Complex.ofReal_ratCast,Complex.norm_real]

/-- Bounds the displacement of a matrix polynomial by its coefficient norm and word lengths. -/
theorem matrix_polynomial_displacement (p : MultiPolynomial n ℚ) {k : ℕ}
    (hp : MultiDegreeLE p k) (xs ys : Fin n → CMatrix d)
    (hx : ∀ i, matrixOpNorm (xs i) ≤ 1) (hy : ∀ i, matrixOpNorm (ys i) ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hxy : ∀ i, hsNorm (xs i-ys i) ≤ ε) :
    hsNorm (multiEval xs p-multiEval ys p) ≤ k*coefficientNorm p*ε := by
  classical
  simp only [multiEval,MonoidAlgebra.lift_apply,Finsupp.sum,← Finset.sum_sub_distrib,← smul_sub]
  refine (hsNorm_finset_sum_le _ _).trans ?_
  have hword (w : MultiWord n) (hw : w ∈ p.coeff.support) :
      hsNorm (FreeMonoid.lift xs w-FreeMonoid.lift ys w) ≤ k*ε :=
    (matrix_word_displacement xs ys hx hy hε hxy w).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp w hw)) hε)
  calc
    _ ≤ ∑ w ∈ p.coeff.support, ‖p.coeff w‖*(k*ε) := by
      apply Finset.sum_le_sum
      intro w hw
      rw [hsNorm_rat_smul]
      exact mul_le_mul_of_nonneg_left (hword w hw) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold coefficientNorm; rw [Finsupp.sum]; ring

/-- Bounds the normalized-trace displacement of a matrix polynomial. -/
theorem matrix_polynomial_trace_displacement [NeZero d] (p : MultiPolynomial n ℚ) {k : ℕ}
    (hp : MultiDegreeLE p k) (xs ys : Fin n → CMatrix d)
    (hx : ∀ i, matrixOpNorm (xs i) ≤ 1) (hy : ∀ i, matrixOpNorm (ys i) ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hxy : ∀ i, hsNorm (xs i-ys i) ≤ ε) :
    ‖ThomGame.Analysis.normalizedTrace (multiEval xs p)-ThomGame.Analysis.normalizedTrace (multiEval ys p)‖ ≤
      k*coefficientNorm p*ε := by
  rw [← ThomGame.Analysis.normalizedTrace_sub]
  exact (norm_normalizedTrace_le_hsNorm _).trans (matrix_polynomial_displacement p hp xs ys hx hy hε hxy)

end PolyCounterexample
