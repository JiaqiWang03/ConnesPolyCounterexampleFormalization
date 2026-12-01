module

public import PolyCounterexample.Proof.Rigidity.FilteringScaleBudgets
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

open FilteringParameters Spectral.Filtering
variable {m : ℕ} {lam C : ℝ}

/-- The filtering cutoff has the auxiliary-time binary bound. -/
theorem filtering_mcut_bound (h : PaperInput m lam C) : mcut m lam thetaSp ≤ 2^24 * auxiliaryTime := by
  have hk : dyadic 9 ≤ kappa lam := (initial_input_bounds h).2.2.1
  have hμ := filtering_mu_lower h
  have hprod : dyadic (16384 * auxiliaryTime + 9) ≤ kappa lam * mu m lam thetaSp := by
    rw [dyadic_add]
    have he := mul_le_mul hk hμ (dyadic_pos _).le ((dyadic_pos _).trans_le hk).le
    simpa only [mul_comm] using he
  have hdiv := dyadic_upper_div (a := 1) (by norm_num : (2:ℝ) ≤ 2^1) hprod
  have hlog : dyadicCeil (2 / (kappa lam * mu m lam thetaSp)) ≤ 1 + (16384 * auxiliaryTime + 9) :=
    (dyadicCeil_le_iff _ _).mpr hdiv
  have hceil : ⌈1 / (1 - rho lam)⌉₊ ≤ 2^9 := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [rho, kappa]
  have hlog' : dyadicCeil (2 / (kappa lam * mu m lam thetaSp)) ≤ 2^15 * auxiliaryTime := by
    have hT := auxiliaryTime_large
    apply hlog.trans
    norm_num only [show (2:ℕ)^15 = 32768 by norm_num]
    omega
  exact (Nat.mul_le_mul hceil hlog').trans_eq (by
    rw [← Nat.mul_assoc, ← Nat.pow_add])

/-- The filtering parameter `delta` has its auxiliary-time dyadic lower bound. -/
theorem filtering_delta_lower (h : PaperInput m lam C) :
    dyadic (3 * 2^24 * auxiliaryTime) ≤ delta m lam thetaSp := by
  have hk : dyadic 9 ≤ kappa lam := (initial_input_bounds h).2.2.1
  have hk1 := (initial_input_bounds h).2.2.2.1
  have hμ := filtering_mu_lower h
  have hpow : dyadic (2 * mcut m lam thetaSp) ≤ (1 - kappa lam)^(2 * mcut m lam thetaSp) := by
    have he := pow_le_pow_left₀ (dyadic_pos 1).le
      (show dyadic 1 ≤ 1 - kappa lam by norm_num [dyadic]; linarith) (2 * mcut m lam thetaSp)
    rwa [dyadic_pow, one_mul] at he
  have hprod : dyadic (9 + 16384 * auxiliaryTime + 2 * mcut m lam thetaSp) ≤
      kappa lam * mu m lam thetaSp * (1 - kappa lam)^(2 * mcut m lam thetaSp) := by
    rw [dyadic_add, dyadic_add]
    have hfirst := mul_le_mul hk hμ (dyadic_pos _).le ((dyadic_pos _).trans_le hk).le
    exact mul_le_mul hfirst hpow (dyadic_pos _).le
      ((mul_pos ((dyadic_pos _).trans_le hk) ((dyadic_pos _).trans_le hμ)).le)
  have hdiv := dyadic_lower_div (b := 1) hprod (by norm_num : (0:ℝ) < 2) (by norm_num)
  apply (dyadic_antitone ?_).trans hdiv
  have hc := filtering_mcut_bound h
  have hT := auxiliaryTime_large
  norm_num only [show (2:ℕ)^24 = 16777216 by norm_num] at hc ⊢
  omega

/-- Factor the global dyadic exponent through the auxiliary time scale. -/
theorem J_factor : J = 2^26 * auxiliaryTime := by
  unfold J auxiliaryTime
  rw [← Nat.pow_add]

/-- The relation tolerance fits the spectral approximation budget. -/
theorem spectral_tolerance_budget : SpectralToleranceBudget := by
  intro m lam C h
  have hCpos : 0 < C+1 := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hC : C+1 ≤ (2:ℝ)^81 := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hδ := filtering_delta_lower h
  have he := dyadic_lower_div (b := 81) hδ hCpos hC
  have hJ : 3 * 2^24 * auxiliaryTime + 81 ≤ J := by
    rw [J_factor]
    have hT := auxiliaryTime_large
    norm_num only [show (2:ℕ)^24 = 16777216 by norm_num,
      show (2:ℕ)^26 = 67108864 by norm_num]
    omega
  exact le_min (dyadic_le_one J) ((dyadic_antitone hJ).trans he)

end PolyCounterexample.RigidityParameters
