module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- A quadratic with positive leading coefficient is bounded below on large arguments. -/
theorem quadratic_large_argument_bound (b c d t : ℝ) (ht : 1 ≤ t) :
    b*t^2+c*t+d ≤ (|b|+|c|+|d|)*t^2 := by
  have ht0 : 0 ≤ t := by linarith
  have ht2 : t ≤ t^2 := by nlinarith
  have hone : 1 ≤ t^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg t)
  have hc := mul_le_mul_of_nonneg_right (le_abs_self c) ht0
  have hc2 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg c)
  have hd := mul_le_mul_of_nonneg_left hone (abs_nonneg d)
  nlinarith [le_abs_self d]

/-- An everywhere-nonnegative cubic has nonpositive leading coefficient. -/
theorem cubic_nonnegative_leading_nonpos (a b c d : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a*t^3+b*t^2+c*t+d) : a ≤ 0 := by
  by_contra hn
  have ha : 0 < a := lt_of_not_ge hn
  let B := |b|+|c|+|d|
  let t := (B+1)/a+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : 1 < t := by
    have hd : 0 < (B+1)/a := div_pos (by linarith) ha
    dsimp [t]
    linarith
  have hm : a*t = B+1+a := by dsimp [t]; field_simp
  have hq := quadratic_large_argument_bound b (-c) d t ht.le
  have hh := h (-t)
  have hpos : 0 < (a*t-B)*t^2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  simp only [abs_neg] at hq
  change b*t^2+(-c)*t+d ≤ B*t^2 at hq
  nlinarith

/-- A globally nonnegative cubic on the real line has zero cubic coefficient. -/
theorem cubic_nonnegative_leading_zero (a b c d : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a*t^3+b*t^2+c*t+d) : a = 0 := by
  have hle := cubic_nonnegative_leading_nonpos a b c d h
  have hge := cubic_nonnegative_leading_nonpos (-a) b (-c) d (fun t => by
    have hh := h (-t)
    nlinarith only [hh])
  linarith

/-- A globally nonnegative real quadratic has nonnegative quadratic coefficient. -/
theorem quadratic_nonnegative_leading_nonneg (a b c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a*t^2+b*t+c) : 0 ≤ a := by
  by_contra hn
  have ha : a < 0 := lt_of_not_ge hn
  let t := Real.sqrt ((|c|+1)/(-a))
  have ht : t^2 = (|c|+1)/(-a) := Real.sq_sqrt (div_nonneg (by positivity) (neg_pos.mpr ha).le)
  have hm : a*t^2 = -(|c|+1) := by rw [ht]; field_simp [ha.ne]
  have hp := h t
  have hm' := h (-t)
  nlinarith [le_abs_self c]

end PolyCounterexample
