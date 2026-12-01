module

public import PolyCounterexample.Proof.Rigidity.DyadicArithmetic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

open FilteringParameters
variable {m : ℕ} {lam C : ℝ}

/-- Every permitted paper input has positive spectral gap parameter. -/
theorem paper_lam_pos (h : PaperInput m lam C) : 0 < lam := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- The filtering radius has a uniform dyadic lower bound. -/
theorem filtering_r_lower (h : PaperInput m lam C) : dyadic 13760 ≤ r lam thetaSp := by
  have hl := paper_lam_pos h
  have hn := N_pos hl thetaSp_pos thetaSp_lt_one
  have hN : (N lam thetaSp : ℝ) ≤ 2^60 := by exact_mod_cast filtering_N_bound h
  have hden : 16 * (N lam thetaSp : ℝ) ≤ (2:ℝ)^64 := by nlinarith
  exact dyadic_lower_div (a := 13696) (b := 64) thetaSp_eq.ge
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) hden

/-- The squared filtering radius has the corresponding dyadic lower bound. -/
theorem filtering_r_sq_lower (h : PaperInput m lam C) : dyadic 27520 ≤ (r lam thetaSp)^2 := by
  have hr := pow_le_pow_left₀ (dyadic_pos 13760).le (filtering_r_lower h) 2
  rwa [dyadic_pow] at hr

/-- The filtering parameter `b` has a uniform dyadic lower bound. -/
theorem filtering_b_lower (h : PaperInput m lam C) : dyadic 27573 ≤ b m lam thetaSp := by
  have hm := (initial_input_bounds h).1
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hkb : Kb m lam ≤ (2:ℝ)^50 := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [Kb, K0, kappaPrime, kappa]
  have hden : 8 * Kb m lam ≤ (2:ℝ)^53 := by nlinarith
  exact dyadic_lower_div (a := 27520) (b := 53) (filtering_r_sq_lower h)
    (mul_pos (by norm_num) (Kb_pos (paper_lam_pos h))) hden

/-- The filtering parameter `a` has a uniform dyadic lower bound. -/
theorem filtering_a_lower (h : PaperInput m lam C) : dyadic 27543 ≤ a m lam thetaSp := by
  have hm := (initial_input_bounds h).1
  have hmle : (m : ℝ) ≤ 2^14 := by exact_mod_cast (initial_input_bounds h).2.1
  apply le_min
  · exact (dyadic_antitone (by omega : 2 ≤ 27543)).trans_eq (by norm_num [dyadic])
  · exact dyadic_lower_div (a := 27520) (b := 23) (filtering_r_sq_lower h)
      (mul_pos (by norm_num) (Nat.cast_pos.mpr hm)) (by nlinarith)

/-- The filtering time parameter has an explicit binary-power upper bound. -/
theorem filtering_t_bound (h : PaperInput m lam C) : t m lam thetaSp ≤ 2^55163 := by
  have hb0 : 0 < b m lam thetaSp := (dyadic_pos 27573).trans_le (filtering_b_lower h)
  have hdiv : 192 / b m lam thetaSp ≤ (2:ℝ)^27581 :=
    dyadic_upper_div (a := 8) (b := 27573) (by norm_num) (filtering_b_lower h)
  have hs : (192 / b m lam thetaSp)^2 ≤ (2:ℝ)^55162 := by
    have he := pow_le_pow_left₀ (show 0 ≤ 192 / b m lam thetaSp by positivity) hdiv 2
    rwa [← pow_mul] at he
  have ht : t m lam thetaSp ≤ 2^55162 := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
  exact ht.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end PolyCounterexample.RigidityParameters
