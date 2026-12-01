module

public import PolyCounterexample.Proof.Algebra.Evaluation
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- Normalized trace is additive. -/
@[simp] theorem normalizedTrace_add {d : ℕ} (a b : Mat d) :
    normalizedTrace (a + b) = normalizedTrace a + normalizedTrace b := by
  simp [normalizedTrace, Matrix.trace, Finset.sum_add_distrib, mul_add]

/-- Normalized trace commutes with negation. -/
@[simp] theorem normalizedTrace_neg {d : ℕ} (a : Mat d) :
    normalizedTrace (-a) = -normalizedTrace a := by
  simp [normalizedTrace, Matrix.trace]

/-- Normalized trace preserves subtraction. -/
@[simp] theorem normalizedTrace_sub {d : ℕ} (a b : Mat d) :
    normalizedTrace (a - b) = normalizedTrace a - normalizedTrace b := by
  simp [sub_eq_add_neg]

/-- Normalized trace commutes with integer scalar multiplication. -/
@[simp] theorem normalizedTrace_zsmul {d : ℕ} (m : ℤ) (a : Mat d) :
    normalizedTrace (m • a) = m • normalizedTrace a := by
  simp only [normalizedTrace, Matrix.trace, Matrix.diag, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.smul_apply, ← Finset.smul_sum, mul_smul_comm]

/-- Normalized trace intertwines the matrix and complex star operations. -/
@[simp] theorem normalizedTrace_star {d : ℕ} (a : Mat d) :
    normalizedTrace (star a) = star (normalizedTrace a) := by
  simp [normalizedTrace, Matrix.trace, CStarMatrix.star_eq_conjTranspose,
    CStarMatrix.conjTranspose_apply, star_sum, star_mul, mul_comm]

/-- The identity matrix has normalized trace one in positive dimension. -/
theorem normalizedTrace_one {d : ℕ} (hd : 0 < d) : normalizedTrace (1 : Mat d) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp [normalizedTrace, Matrix.trace, hd']

/-- The matrix numeral two has normalized trace two in positive dimension. -/
theorem normalizedTrace_two {d : ℕ} (hd : 0 < d) : normalizedTrace (2 : Mat d) = 2 := by
  rw [show (2 : Mat d) = 1 + 1 by norm_num, normalizedTrace_add, normalizedTrace_one hd]
  norm_num

/-- The normalized trace of a matrix has norm at most the matrix norm. -/
theorem normalizedTrace_norm_le {d : ℕ} (hd : 0 < d) (a : Mat d) :
    ‖normalizedTrace a‖ ≤ ‖a‖ := by
  have ht : ‖Matrix.trace (CStarMatrix.ofMatrix.symm a)‖ ≤ (d : ℝ) * ‖a‖ := by
    calc
      ‖Matrix.trace (CStarMatrix.ofMatrix.symm a)‖ ≤ ∑ i : Fin d, ‖a i i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ‖a‖ := Finset.sum_le_sum fun _ _ => CStarMatrix.norm_entry_le_norm
      _ = (d : ℝ) * ‖a‖ := by simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    ‖normalizedTrace a‖ = ‖Matrix.trace (CStarMatrix.ofMatrix.symm a)‖ / (d : ℝ) := by
      simp [normalizedTrace, norm_inv, div_eq_mul_inv, mul_comm]
    _ ≤ ‖a‖ := (div_le_iff₀ hd').mpr (by simpa [mul_comm] using ht)

/-- Every contraction has nonnegative real normalized penalty trace. -/
theorem penalty_trace_nonneg {d : ℕ} (hd : 0 < d) (a : Mat d) (ha : ‖a‖ ≤ 1) :
    0 ≤ (normalizedTrace ((2 : Mat d) - a - star a)).re := by
  have h := (Complex.re_le_norm (normalizedTrace a)).trans ((normalizedTrace_norm_le hd a).trans ha)
  simp only [normalizedTrace_sub, normalizedTrace_two hd, normalizedTrace_star,
    Complex.sub_re, Complex.star_def, Complex.conj_re]
  norm_num at *
  linarith

/-- The real normalized trace of the signal expression is bounded below by `-3`. -/
theorem signal_trace_lower {d : ℕ} (hd : 0 < d) (a : Mat d) (ha : ‖a‖ ≤ 1) :
    -3 ≤ (normalizedTrace (-(1 : Mat d) + a + star a)).re := by
  have h := Complex.re_le_norm (-normalizedTrace a)
  simp only [Complex.neg_re, norm_neg] at h
  have hn := (normalizedTrace_norm_le hd a).trans ha
  simp only [normalizedTrace_add, normalizedTrace_neg, normalizedTrace_one hd,
    normalizedTrace_star, Complex.add_re, Complex.neg_re, Complex.one_re,
    Complex.star_def, Complex.conj_re]
  linarith

end PolyCounterexample
