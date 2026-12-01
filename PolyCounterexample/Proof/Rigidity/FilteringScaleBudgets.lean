module

public import PolyCounterexample.Proof.Rigidity.GammaBudget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

open FilteringParameters
variable {m : ℕ} {lam C : ℝ} {T : ℕ}

/-- A dyadic lower bound for `v` at any sufficiently large time scale. -/
theorem filtering_v_lower_of_gamma (h : PaperInput m lam C) (hT : 65536 ≤ T)
    (hgamma : dyadic (16*T) ≤ gamma m lam thetaSp) : dyadic (256 * T) ≤ v m lam thetaSp := by
  rcases initial_input_bounds h with ⟨hm, hmb, _, _, _, _, _, hC0, _, _, _⟩
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hmR : (m : ℝ) ≤ 2^14 := by exact_mod_cast hmb
  have hCpos := C0_pos (paper_lam_pos h)
  have hden : 128 * (m : ℝ) * C0 lam ≤ (2:ℝ)^59 := by
    have he := mul_le_mul hmR hC0 hCpos.le (by positivity : (0:ℝ) ≤ 2^14)
    nlinarith
  have h₂ := dyadic_lower_div (a := 27520) (b := 59) (filtering_r_sq_lower h)
    (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hm)) hCpos) hden
  have h₃ := dyadic_lower_div (a := 27520) (b := 21) (filtering_r_sq_lower h)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hm)) (by nlinarith : 128 * (m:ℝ) ≤ 2^21)
  have hγ : dyadic (128 * T) ≤ (gamma m lam thetaSp)^8 := by
    have he := pow_le_pow_left₀ (dyadic_pos _).le hgamma 8
    rwa [dyadic_scaled_pow] at he
  have h₄ := dyadic_lower_div (b := 2) hγ (by norm_num : (0:ℝ) < 3) (by norm_num)
  unfold v
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · exact (dyadic_antitone (by omega : 1 ≤ 256 * T)).trans_eq (by norm_num [dyadic])
  · exact (dyadic_antitone (by omega)).trans h₂
  · exact (dyadic_antitone (by omega)).trans h₃
  · exact (dyadic_antitone (by omega)).trans h₄

/-- A dyadic lower bound for `alpha` obtained by squaring the `v` bound. -/
theorem filtering_alpha_lower_of_gamma (h : PaperInput m lam C) (hT : 65536 ≤ T)
    (hgamma : dyadic (16*T) ≤ gamma m lam thetaSp) : dyadic (512 * T) ≤ alpha m lam thetaSp := by
  have he := pow_le_pow_left₀ (dyadic_pos _).le (filtering_v_lower_of_gamma h hT hgamma) 2
  rwa [dyadic_scaled_pow] at he

/-- A dyadic lower bound for `beta` at the selected time scale. -/
theorem filtering_beta_lower_of_gamma (h : PaperInput m lam C) (hT : 65536 ≤ T)
    (hgamma : dyadic (16*T) ≤ gamma m lam thetaSp) : dyadic (2048 * T) ≤ beta m lam thetaSp := by
  have hα : dyadic (1024 * T) ≤ (alpha m lam thetaSp)^2 := by
    have he := pow_le_pow_left₀ (dyadic_pos _).le (filtering_alpha_lower_of_gamma h hT hgamma) 2
    rwa [dyadic_scaled_pow] at he
  have hαdiv := dyadic_lower_div (b := 6) hα (by norm_num : (0:ℝ) < 64) (by norm_num)
  have hθ := dyadic_lower_div (a := 13696) (b := 4) thetaSp_eq.ge
    (by norm_num : (0:ℝ) < 16) (by norm_num)
  exact le_min ((dyadic_antitone (by omega)).trans hθ) ((dyadic_antitone (by omega)).trans hαdiv)

/-- An upper binary-power bound for the filtering length `L`. -/
theorem filtering_L_bound_of_gamma (h : PaperInput m lam C) (hT : 65536 ≤ T)
    (hgamma : dyadic (16*T) ≤ gamma m lam thetaSp) : L m lam thetaSp ≤ 2^(4096 * T) := by
  have hk : dyadic 9 ≤ kappa lam := (initial_input_bounds h).2.2.1
  have hb := filtering_beta_lower_of_gamma h hT hgamma
  have hprod : dyadic (2048 * T + 9) ≤ kappa lam * beta m lam thetaSp := by
    rw [dyadic_add]
    have he := mul_le_mul hk hb (dyadic_pos _).le ((dyadic_pos _).trans_le hk).le
    simpa only [mul_comm] using he
  have hdiv := dyadic_upper_div (a := 1) (by norm_num : (2:ℝ) ≤ 2^1) hprod
  have hceil : ⌈2 / (kappa lam * beta m lam thetaSp)⌉₊ ≤ 2^(1 + (2048 * T + 9)) := by
    exact ceil_le_two_pow hdiv
  apply max_le
  · exact (filtering_N_bound h).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact hceil.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- A dyadic lower bound for `mu` from the `L` and `beta` bounds. -/
theorem filtering_mu_lower_of_gamma (h : PaperInput m lam C) (hT : 65536 ≤ T)
    (hgamma : dyadic (16*T) ≤ gamma m lam thetaSp) : dyadic (16384 * T) ≤ mu m lam thetaSp := by
  have hm := (initial_input_bounds h).1
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hLpos : (0:ℝ) < L m lam thetaSp :=
    Nat.cast_pos.mpr (L_pos (m := m) (paper_lam_pos h) thetaSp_pos thetaSp_lt_one)
  have hL : (L m lam thetaSp : ℝ) ≤ (2:ℝ)^(4096 * T) := by
    exact cast_le_two_pow (filtering_L_bound_of_gamma h hT hgamma)
  have hL2 : (L m lam thetaSp : ℝ)^2 ≤ (2:ℝ)^(8192 * T) := by
    have he := pow_le_pow_left₀ hLpos.le hL 2
    rwa [← pow_mul, Nat.mul_right_comm] at he
  have hβ2 : dyadic (4096 * T) ≤ (beta m lam thetaSp)^2 := by
    have he := pow_le_pow_left₀ (dyadic_pos _).le (filtering_beta_lower_of_gamma h hT hgamma) 2
    rwa [dyadic_scaled_pow] at he
  have hden : 4 * (L m lam thetaSp : ℝ)^2 ≤ (2:ℝ)^(2 + 8192 * T) := by
    rw [pow_add]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      mul_le_mul_of_nonneg_left hL2 (by norm_num : (0:ℝ) ≤ 4)
  have he := dyadic_lower_div hβ2 (by positivity : 0 < 4 * (L m lam thetaSp : ℝ)^2) hden
  exact (dyadic_antitone (by have := hT; omega)).trans he

/-- The auxiliary-time dyadic lower bound for `v`. -/
theorem filtering_v_lower (h : PaperInput m lam C) : dyadic (256 * auxiliaryTime) ≤ v m lam thetaSp :=
  filtering_v_lower_of_gamma h auxiliaryTime_large (filtering_gamma_lower h)

/-- The auxiliary-time dyadic lower bound for `alpha`. -/
theorem filtering_alpha_lower (h : PaperInput m lam C) : dyadic (512 * auxiliaryTime) ≤ alpha m lam thetaSp :=
  filtering_alpha_lower_of_gamma h auxiliaryTime_large (filtering_gamma_lower h)

/-- The auxiliary-time dyadic lower bound for `beta`. -/
theorem filtering_beta_lower (h : PaperInput m lam C) : dyadic (2048 * auxiliaryTime) ≤ beta m lam thetaSp :=
  filtering_beta_lower_of_gamma h auxiliaryTime_large (filtering_gamma_lower h)

/-- The auxiliary-time upper bound for the filtering length `L`. -/
theorem filtering_L_bound (h : PaperInput m lam C) : L m lam thetaSp ≤ 2^(4096 * auxiliaryTime) :=
  filtering_L_bound_of_gamma h auxiliaryTime_large (filtering_gamma_lower h)

/-- The auxiliary-time dyadic lower bound for `mu`. -/
theorem filtering_mu_lower (h : PaperInput m lam C) : dyadic (16384 * auxiliaryTime) ≤ mu m lam thetaSp :=
  filtering_mu_lower_of_gamma h auxiliaryTime_large (filtering_gamma_lower h)

end PolyCounterexample.RigidityParameters
