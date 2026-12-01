module

public import PolyCounterexample.Proof.Matrix.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- A finite sum of matrices with nonnegative real traces has nonnegative real trace. -/
theorem normalizedTrace_sum_re_nonneg {d : ℕ} (xs : List (Mat d))
    (h : ∀ x ∈ xs, 0 ≤ (normalizedTrace x).re) :
    0 ≤ (normalizedTrace xs.sum).re := by
  induction xs with
  | nil => simp [normalizedTrace, Matrix.trace]
  | cons a xs ih =>
    simp only [List.sum_cons, normalizedTrace_add, Complex.add_re]
    exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- The total penalty is nonnegative for selfadjoint contractions in positive dimension. -/
theorem totalPenalty_nonneg {d : ℕ} (hd : 0 < d)
    (xs : Fin 6 → Mat d) (hxs : ∀ i, ‖xs i‖ ≤ 1) : 0 ≤ totalPenalty xs := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  apply normalizedTrace_sum_re_nonneg
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact penalty_trace_nonneg hd _ (word_norm_le_one xs hxs w)

/-- The signal trace lower bound gives a penalty-dependent lower bound for the polynomial trace. -/
theorem polynomial_trace_lower {d : ℕ} (hd : 0 < d)
    (xs : Fin 6 → Mat d) (hsa : ∀ i, IsSelfAdjoint (xs i))
    (hxs : ∀ i, ‖xs i‖ ≤ 1) (m : ℤ) :
    -3 + (m : ℝ) * totalPenalty xs ≤ (normalizedTrace (eval xs (polynomial m))).re := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have h := signal_trace_lower hd (FreeMonoid.lift xs omega) (word_norm_le_one xs hxs omega)
  rw [eval_polynomial xs (fun i => (hsa i).star_eq) m]
  change -3 + (m : ℝ) * totalPenalty xs ≤
    (normalizedTrace (-1 + FreeMonoid.lift xs omega + star (FreeMonoid.lift xs omega) +
      m • penaltyPart xs)).re
  rw [normalizedTrace_add, normalizedTrace_zsmul, Complex.add_re]
  simpa only [totalPenalty, zsmul_eq_mul, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_comm] using
    add_le_add_right h ((m : ℝ) * totalPenalty xs)

/-- The large-penalty branch in the proof of Theorem 5.10. -/
theorem f_trace_ge_one_of_large_penalty {d : ℕ} (hd : 0 < d)
    (xs : Fin 6 → Mat d) (hsa : ∀ i, IsSelfAdjoint (xs i))
    (hxs : ∀ i, ‖xs i‖ ≤ 1) (hlarge : 4 ≤ (M : ℝ) * totalPenalty xs) :
    1 ≤ (normalizedTrace (eval xs f)).re := by
  have h := polynomial_trace_lower hd xs hsa hxs M
  change -3 + (M : ℝ) * totalPenalty xs ≤ (normalizedTrace (eval xs f)).re at h
  linarith

end PolyCounterexample
