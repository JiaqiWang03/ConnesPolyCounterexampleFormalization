module

public import PolyCounterexample.Proof.Rigidity.PartitionBudgets
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

open FilteringParameters
variable {m : ℕ} {lam C : ℝ}

/-- The auxiliary time scale is at least `65536`. -/
theorem auxiliaryTime_large : 65536 ≤ auxiliaryTime :=
  (show 65536 ≤ (2:ℕ)^16 by norm_num).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The filtering time parameter is bounded by the auxiliary time scale. -/
theorem t_le_auxiliaryTime (h : PaperInput m lam C) : t m lam thetaSp ≤ auxiliaryTime :=
  (filtering_t_bound h).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The filtering gain `gamma` has the auxiliary-time dyadic lower bound. -/
theorem filtering_gamma_lower (h : PaperInput m lam C) :
    dyadic (16 * auxiliaryTime) ≤ gamma m lam thetaSp := by
  rcases initial_input_bounds h with ⟨hm, _, hk, _, _, _, _, _, _, _, hKγ⟩
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hsmall (n : ℕ) (hn : n ≤ 65536) : dyadic (16 * auxiliaryTime) ≤ dyadic n :=
    dyadic_antitone (by have := auxiliaryTime_large; omega)
  have hk2 : dyadic 18 ≤ (kappa lam)^2 := by
    have hp := pow_le_pow_left₀ (dyadic_pos 9).le hk 2
    rwa [dyadic_pow] at hp
  have hkbound : dyadic 38 ≤ (kappa lam)^2 / 2^20 :=
    dyadic_lower_div (b := 20) hk2 (by positivity) le_rfl
  have hγbound : dyadic 27605 ≤ (r lam thetaSp)^2 / (8 * Kgamma m lam) :=
    dyadic_lower_div (a := 27520) (b := 85) (filtering_r_sq_lower h)
      (mul_pos (by norm_num) (Kgamma_pos (paper_lam_pos h))) (by nlinarith)
  have hb : dyadic 27595 ≤ b m lam thetaSp / 2^22 :=
    dyadic_lower_div (b := 22) (filtering_b_lower h) (by positivity) le_rfl
  have hab : dyadic 55116 ≤ a m lam thetaSp * b m lam thetaSp := by
    rw [show (55116 : ℕ) = 27543 + 27573 by rfl, dyadic_add]
    exact mul_le_mul (filtering_a_lower h) (filtering_b_lower h) (dyadic_pos _).le
      ((dyadic_pos _).trans_le (filtering_a_lower h)).le
  have hden : 168 * (2:ℝ)^(8 * t m lam thetaSp) ≤ (2:ℝ)^(8 + 8 * t m lam thetaSp) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num : (168:ℝ) ≤ 2^8) (by positivity)
  have hlast := dyadic_lower_div hab (by positivity : 0 < 168 * (2:ℝ)^(8 * t m lam thetaSp)) hden
  have hlast' : dyadic (16 * auxiliaryTime) ≤
      a m lam thetaSp * b m lam thetaSp / (168 * (2:ℝ)^(8 * t m lam thetaSp)) := by
    apply (dyadic_antitone ?_).trans hlast
    have := t_le_auxiliaryTime h
    have := auxiliaryTime_large
    omega
  unfold gamma
  exact le_min ((hsmall 2 (by omega)).trans_eq (by norm_num [dyadic]))
    (le_min ((hsmall 38 (by omega)).trans hkbound)
      (le_min ((hsmall 27605 (by omega)).trans hγbound)
        (le_min ((hsmall 27595 (by omega)).trans hb) hlast')))

end PolyCounterexample.RigidityParameters
