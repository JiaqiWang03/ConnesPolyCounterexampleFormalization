module

public import PolyCounterexample.Spec.Filtering
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral.Filtering

theorem dyadicCeil_le_iff (s : ℝ) (n : ℕ) :
    dyadicCeil s ≤ n ↔ s ≤ (2 : ℝ)^n := by
  rw [dyadicCeil, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  norm_cast

theorem dyadicCeil_spec (s : ℝ) : s ≤ (2 : ℝ)^(dyadicCeil s) :=
  (dyadicCeil_le_iff s _).mp le_rfl

theorem dyadicCeil_pos (s : ℝ) (hs : 1 < s) : 0 < dyadicCeil s := by
  have h := dyadicCeil_spec s
  by_contra hn
  have : dyadicCeil s = 0 := by omega
  rw [this, pow_zero] at h
  linarith

/-- A reciprocal form of Bernoulli's bound, proved with finite powers. -/
theorem reciprocal_decay (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + (n : ℝ) * a) * (1 - a)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (1 + ((n : ℝ) + 1) * a) * (1 - a) ≤ 1 + (n : ℝ) * a := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sq_nonneg a)]
    have he := mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith : 0 ≤ 1 - a) n)
    rw [pow_succ]
    push_cast
    nlinarith

theorem ceil_reciprocal_half (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 - a)^⌈1 / a⌉₊ ≤ 1 / 2 := by
  have hc : 1 ≤ (⌈1 / a⌉₊ : ℝ) * a := (div_le_iff₀ ha0).mp (Nat.le_ceil (1 / a))
  have he := reciprocal_decay a ha0.le ha1 ⌈1 / a⌉₊
  have hp : 0 ≤ (1 - a)^⌈1 / a⌉₊ := pow_nonneg (by linarith) _
  nlinarith

/-- Choose a dyadic number of reciprocal steps giving decay below `η`. -/
theorem dyadic_decay (a η : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hη : 0 < η) :
    (1 - a)^(⌈1 / a⌉₊ * dyadicCeil (1 / η)) ≤ η := by
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ 1 - a) _)
    (ceil_reciprocal_half a ha0 ha1) _).trans ?_
  rw [one_div_pow]
  have hd : 1 ≤ (2 : ℝ)^(dyadicCeil (1 / η)) * η :=
    (div_le_iff₀ hη).mp (dyadicCeil_spec (1 / η))
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem decay_of_budget (a η : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hη : 0 ≤ η)
    (n : ℕ) (hbudget : 1 ≤ (n : ℝ) * a * η) : (1 - a)^n ≤ η := by
  have he := mul_le_mul_of_nonneg_right (reciprocal_decay a ha0 ha1 n) hη
  have hp : 0 ≤ (1 - a)^n := pow_nonneg (by linarith) _
  have hb := mul_le_mul_of_nonneg_right hbudget hp
  nlinarith

end PolyCounterexample.Spectral.Filtering
