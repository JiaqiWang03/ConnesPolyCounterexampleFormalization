module

public import PolyCounterexample.Proof.Spectral.FilteringParameters
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FilteringParameters

variable {m : ℕ} [NeZero m] {lam theta : ℝ}

theorem a_le_quarter : a m lam theta ≤ 1 / 4 := min_le_left _ _

theorem gamma_le_b : gamma m lam theta ≤ b m lam theta / 2^22 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

theorem gamma_le_mixing : gamma m lam theta ≤
    a m lam theta * b m lam theta / (168 * 2^(8 * t m lam theta)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

theorem t_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < t m lam theta := by
  have hb := b_pos (m := m) hl ht ht1
  have he : 0 < (192 / b m lam theta)^2 := by positivity
  have h := Nat.one_le_ceil_iff.mpr he
  exact h

theorem exp_four_nat_le_dyadic (n : ℕ) : Real.exp (4 * (n : ℝ)) ≤ (2 : ℝ)^(8 * n) := by
  calc
    _ = (Real.exp 1)^(4 * n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ (4 : ℝ)^(4 * n) := pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      congr 1
      omega

theorem t_sqrt_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    64 / Real.sqrt (t m lam theta : ℝ) ≤ b m lam theta / 3 := by
  have hb := b_pos (m := m) hl ht ht1
  have ht0 : (0 : ℝ) < t m lam theta := by exact_mod_cast t_pos (m := m) hl ht ht1
  have hs : 192 / b m lam theta ≤ Real.sqrt (t m lam theta : ℝ) :=
    Real.le_sqrt_of_sq_le (Nat.le_ceil ((192 / b m lam theta)^2))
  have hm := (div_le_iff₀ hb).mp hs
  apply (div_le_iff₀ (Real.sqrt_pos.mpr ht0)).mpr
  nlinarith

theorem gamma_square_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    74 * (gamma m lam theta)^2 ≤ b m lam theta / 3 := by
  have hg := gamma_pos (m := m) hl ht ht1
  have hg1 := gamma_le_quarter (m := m) (lam := lam) (theta := theta)
  have hgb := gamma_le_b (m := m) (lam := lam) (theta := theta)
  nlinarith

theorem gamma_mixing_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    56 * (2 : ℝ)^(8 * t m lam theta) * gamma m lam theta / a m lam theta ≤ b m lam theta / 3 := by
  have ha := a_pos (m := m) hl ht ht1
  have hg := gamma_le_mixing (m := m) (lam := lam) (theta := theta)
  have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 168 * 2^(8 * t m lam theta))).mp hg
  apply (div_le_iff₀ ha).mpr
  nlinarith

/-- Bound all three orthogonalization error contributions by the mixing budget. -/
theorem orthogonalization_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    2 * (37 * (gamma m lam theta)^2) +
      8 * Real.exp (4 * (t m lam theta : ℝ)) * Real.sqrt (37 * (gamma m lam theta)^2) / a m lam theta +
      64 * (t m lam theta : ℝ)^(-(1 / 2 : ℝ)) ≤ b m lam theta := by
  have hg := gamma_pos (m := m) hl ht ht1
  have ha := a_pos (m := m) hl ht ht1
  have ht0 : (0 : ℝ) < t m lam theta := by exact_mod_cast t_pos (m := m) hl ht ht1
  have hs : Real.sqrt (37 * (gamma m lam theta)^2) ≤ 7 * gamma m lam theta := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (gamma m lam theta)]⟩
  have hexp := exp_four_nat_le_dyadic (t m lam theta)
  have hprod := div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 8)) hs
      (Real.sqrt_nonneg _) (by positivity)) ha.le
  have hp : (t m lam theta : ℝ)^(-(1 / 2 : ℝ)) = (Real.sqrt (t m lam theta : ℝ))⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  rw [hp]
  have h1 := gamma_square_budget (m := m) hl ht ht1
  have h2 := gamma_mixing_budget (m := m) hl ht ht1
  have h3 := t_sqrt_budget (m := m) hl ht ht1
  simp only [div_eq_mul_inv] at hprod h2 h3 ⊢
  nlinarith

end PolyCounterexample.FilteringParameters
