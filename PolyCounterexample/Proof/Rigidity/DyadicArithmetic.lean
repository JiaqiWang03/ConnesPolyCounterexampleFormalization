module

public import PolyCounterexample.Proof.Rigidity.InitialBudgets
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

/-- A symbolic dyadic lower bound; exponents may themselves be very large. -/
def dyadic (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

/-- Every symbolic dyadic constant is positive. -/
theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

/-- Symbolic dyadic constants decrease as the exponent increases. -/
theorem dyadic_antitone {a b : ℕ} (h : a ≤ b) : dyadic b ≤ dyadic a := by
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_right₀ (by norm_num) h

/-- Dyadic exponents add under multiplication. -/
theorem dyadic_add (a b : ℕ) : dyadic (a+b) = dyadic a * dyadic b := by
  simp only [dyadic, pow_add, mul_inv]

/-- Powers of dyadic constants multiply the exponent. -/
theorem dyadic_pow (a b : ℕ) : (dyadic a)^b = dyadic (a*b) := by
  rw [dyadic, dyadic, inv_pow, ← pow_mul]

/-- Powering a scaled dyadic exponent commutes the two factors. -/
theorem dyadic_scaled_pow (a t b : ℕ) : (dyadic (a*t))^b = dyadic ((a*b)*t) := by
  rw [dyadic_pow, Nat.mul_right_comm]

/-- A real power-of-two bound gives the corresponding natural-ceiling bound. -/
theorem ceil_le_two_pow {x : ℝ} {a : ℕ} (h : x ≤ (2:ℝ)^a) : ⌈x⌉₊ ≤ (2:ℕ)^a := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact h

/-- Natural power-of-two bounds specialize to real casts. -/
theorem cast_le_two_pow {n a : ℕ} (h : n ≤ (2:ℕ)^a) : (n:ℝ) ≤ (2:ℝ)^a := by
  have he : (n:ℝ) ≤ ((2:ℕ)^a : ℕ) := Nat.cast_le.mpr h
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

/-- Multiplication by a binary power cancels a dyadic factor. -/
theorem dyadic_mul_cancel (a b : ℕ) : dyadic (a+b) * (2:ℝ)^b = dyadic a := by
  rw [dyadic_add, mul_assoc]
  have h : dyadic b * (2:ℝ)^b = 1 := inv_mul_cancel₀ (by positivity)
  rw [h, mul_one]

/-- Every symbolic dyadic constant is at most one. -/
theorem dyadic_le_one (a : ℕ) : dyadic a ≤ 1 := by
  simpa only [dyadic, pow_zero, inv_one] using dyadic_antitone (Nat.zero_le a)

/-- A lower dyadic bound for a quotient from bounds on numerator and denominator. -/
theorem dyadic_lower_div {x y : ℝ} {a b : ℕ} (hx : dyadic a ≤ x)
    (hy0 : 0 < y) (hy : y ≤ (2:ℝ)^b) : dyadic (a+b) ≤ x/y := by
  apply (le_div_iff₀ hy0).mpr
  exact ((mul_le_mul_of_nonneg_left hy (dyadic_pos (a+b)).le).trans_eq (dyadic_mul_cancel a b)).trans hx

/-- An upper binary-power bound for a quotient with dyadic denominator control. -/
theorem dyadic_upper_div {x y : ℝ} {a b : ℕ} (hx : x ≤ (2:ℝ)^a)
    (hy : dyadic b ≤ y) : x/y ≤ (2:ℝ)^(a+b) := by
  have hy0 : 0 < y := (dyadic_pos b).trans_le hy
  apply (div_le_iff₀ hy0).mpr
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ (2:ℝ)^(a+b) by positivity)
  have he : (2:ℝ)^(a+b) * dyadic b = (2:ℝ)^a := by
    rw [pow_add, mul_assoc, dyadic, mul_inv_cancel₀ (by positivity), mul_one]
  rw [he] at h
  exact hx.trans h

end PolyCounterexample.RigidityParameters
