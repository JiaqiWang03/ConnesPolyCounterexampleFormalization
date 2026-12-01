module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- The scalar quartic whose zeros are the four rounding targets. -/
def scalarChi (t : ℝ) : ℝ := 4*t*(4*t-1)*(4*t-2)*(4*t-3)

/-- The scalar cubic used to define the corner polynomial. -/
def scalarCorner (t : ℝ) : ℝ := -(1/6)*((4*t-1)*(4*t-2)*(4*t-3))

/-- Rounds a real number to the nearest certified endpoint in the piecewise scheme. -/
def scalarRound (t : ℝ) : ℝ :=
  if t ≤ 1/8 then 0 else if t ≤ 3/8 then 1/4 else if t ≤ 5/8 then 1/2 else 3/4

/-- Scalar rounding takes one of the four values `0`, `1/4`, `1/2`, or `3/4`. -/
theorem scalarRound_values (t : ℝ) :
    scalarRound t = 0 ∨ scalarRound t = 1/4 ∨ scalarRound t = 1/2 ∨ scalarRound t = 3/4 := by
  unfold scalarRound
  split_ifs <;> simp

/-- Scalar rounding takes values of absolute value at most one. -/
theorem scalarRound_abs_le (t : ℝ) : |scalarRound t| ≤ 1 := by
  rcases scalarRound_values t with h | h | h | h <;> rw [h] <;> norm_num

/-- Every rounded value is a zero of `scalarChi`. -/
theorem scalarChi_round (t : ℝ) : scalarChi (scalarRound t) = 0 := by
  rcases scalarRound_values t with h | h | h | h <;> rw [h] <;> norm_num [scalarChi]

/-- At a zero of `scalarChi`, the scalar corner value is either zero or one. -/
theorem scalarCorner_projection {t : ℝ} (ht : scalarChi t = 0) :
    scalarCorner t = 0 ∨ scalarCorner t = 1 := by
  have h4 : (4:ℝ) ≠ 0 := by norm_num
  simp only [scalarChi,mul_eq_zero,h4,false_or] at ht
  rcases ht with ((h | h) | h) | h
  · have : t = 0 := by linarith
    right
    norm_num [scalarCorner,this]
  · have : t = 1/4 := by linarith
    left
    norm_num [scalarCorner,this]
  · have : t = 1/2 := by linarith
    left
    norm_num [scalarCorner,this]
  · have : t = 3/4 := by linarith
    left
    norm_num [scalarCorner,this]

private theorem rounding_factor_bound (s a b c : ℝ)
    (ha : 1/2 ≤ |a|) (hb : 1/2 ≤ |b|) (hc : 1/2 ≤ |c|) :
    |s| ≤ 2*|4*s*a*b*c| := by
  have hab : (1/4:ℝ) ≤ |a| * |b| := by nlinarith
  have habc : (1/8:ℝ) ≤ |a| * |b| * |c| := by nlinarith
  simp only [abs_mul,show |(4:ℝ)| = 4 by norm_num]
  nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr habc)]

/-- The scalar estimate in B.3 holds on all real numbers, hence in
particular on the spectrum of any selfadjoint contraction. -/
theorem scalarRound_error (t : ℝ) : |t-scalarRound t| ≤ 2*|scalarChi t| := by
  unfold scalarRound
  split_ifs with h0 h1 h2
  · simpa only [sub_zero,scalarChi] using rounding_factor_bound t (4*t-1) (4*t-2) (4*t-3)
      (by linarith [neg_le_abs (4*t-1)]) (by linarith [neg_le_abs (4*t-2)])
      (by linarith [neg_le_abs (4*t-3)])
  · have h := rounding_factor_bound (t-1/4) (4*t) (4*t-2) (4*t-3)
      (by linarith [le_abs_self (4*t)]) (by linarith [neg_le_abs (4*t-2)])
      (by linarith [neg_le_abs (4*t-3)])
    rw [show scalarChi t = 4*(t-1/4)*(4*t)*(4*t-2)*(4*t-3) by unfold scalarChi; ring]
    exact h
  · have h := rounding_factor_bound (t-1/2) (4*t) (4*t-1) (4*t-3)
      (by linarith [le_abs_self (4*t)]) (by linarith [le_abs_self (4*t-1)])
      (by linarith [neg_le_abs (4*t-3)])
    rw [show scalarChi t = 4*(t-1/2)*(4*t)*(4*t-1)*(4*t-3) by unfold scalarChi; ring]
    exact h
  · have h := rounding_factor_bound (t-3/4) (4*t) (4*t-1) (4*t-2)
      (by linarith [le_abs_self (4*t)]) (by linarith [le_abs_self (4*t-1)])
      (by linarith [le_abs_self (4*t-2)])
    rw [show scalarChi t = 4*(t-3/4)*(4*t)*(4*t-1)*(4*t-2) by unfold scalarChi; ring]
    exact h

end PolyCounterexample.TwoVariable
