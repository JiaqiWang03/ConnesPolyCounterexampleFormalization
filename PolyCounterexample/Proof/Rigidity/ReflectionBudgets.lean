module

public import PolyCounterexample.Proof.Rigidity.AlgebraBudgets
public import PolyCounterexample.Proof.Normalization.Parameters
import Mathlib.Tactic

@[expose] public noncomputable section
set_option exponentiation.threshold 4096

namespace PolyCounterexample.RigidityParameters

open NormalizationParameters

/-- The relation tolerance is dominated by the algebraic tolerance. -/
theorem relationTolerance_le_zetaAlg : relationTolerance ≤ zetaAlg := by
  apply dyadic_antitone
  rw [J_factor]
  have h := auxiliaryTime_large
  norm_num only [show (2 : ℕ)^26 = 67108864 by norm_num]
  omega

/-- The relation tolerance is dominated by the normalization epsilon. -/
theorem relationTolerance_le_epsilon : relationTolerance ≤ epsilon :=
  relationTolerance_le_zetaAlg.trans (by norm_num [zetaAlg, epsilon])

/-- The inverse square root of `k` is at most 24. -/
theorem inv_sqrt_k_le : (Real.sqrt k)⁻¹ ≤ 24 := by
  have hs : (1/24 : ℝ) ≤ Real.sqrt k :=
    (Real.le_sqrt (by norm_num) k_pos.le).mpr (by norm_num [k])
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr k_pos)).mpr
  nlinarith

/-- The paper spectral coefficient is bounded by `(sqrt k)⁻¹`. -/
theorem spectral_coefficient_le {m : ℕ} {lam C : ℝ} (h : PaperInput m lam C) :
    Real.sqrt (2 / lam) ≤ (Real.sqrt k)⁻¹ := by
  rw [← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [k]

/-- The compression error fits inside `eta`. -/
theorem compression_budget : (Real.sqrt k)⁻¹ * (168 * epsilon) + epsilon ≤ eta := by
  have he := mul_le_mul_of_nonneg_right inv_sqrt_k_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 168) epsilon_pos.le)
  have hb : 24 * (168 * epsilon) + epsilon ≤ eta := by norm_num [epsilon, eta]
  linarith

/-- The centralization error fits inside `512 * epsilon / k`. -/
theorem centralization_budget : (Real.sqrt k)⁻¹ * (6 * epsilon) + epsilon ≤ 512 * epsilon / k := by
  have he := mul_le_mul_of_nonneg_right inv_sqrt_k_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) epsilon_pos.le)
  have hb : 24 * (6 * epsilon) + epsilon ≤ 512 * epsilon / k := by norm_num [epsilon, k]
  linarith

/-- The accumulated reflection terms fit inside `5 * output`. -/
theorem reflection_budget : epsilon + 2 * (512 * epsilon / k + output) ≤ 5 * output := by
  norm_num [epsilon, k, output]

end PolyCounterexample.RigidityParameters
