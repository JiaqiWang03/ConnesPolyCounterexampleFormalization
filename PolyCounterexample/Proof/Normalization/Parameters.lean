module

public import PolyCounterexample.Spec.Normalization
public import PolyCounterexample.Proof.Normalization.CenterInvariance
public import PolyCounterexample.Proof.Spectral.FilteringDecay
import Mathlib.Tactic

@[expose] public noncomputable section
set_option exponentiation.threshold 4096

namespace PolyCounterexample.NormalizationParameters

theorem k_pos : 0 < k := by norm_num [k]

theorem k_le_one : k ≤ 1 := by norm_num [k]

theorem epsilon_pos : 0 < epsilon := by unfold epsilon; positivity

theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem zeta_pos : 0 < zeta := by unfold zeta; positivity

theorem zeta_lt_one : zeta < 1 := by norm_num [zeta]

theorem averagingTime_pos : 1 ≤ averagingTime := by norm_num [averagingTime]

theorem partitionBudget_eq : partitionBudget = (2^1578)⁻¹ := by
  unfold partitionBudget zeta
  rw [← inv_pow, ← pow_mul]
  norm_num

/-- Repeated blocks of 1024 steps give the paper's finite decay estimate. -/
theorem mixing_decay : Real.sqrt ((1 - k / 2)^averagingTime) ≤ (2^2048)⁻¹ := by
  have hq : 0 ≤ 1 - k / 2 := by norm_num [k]
  have hblock : (1 - k / 2)^1024 ≤ (1 / 2 : ℝ) := by
    have h := Spectral.Filtering.ceil_reciprocal_half (1 / 1024) (by norm_num) (by norm_num)
    norm_num only [one_div_div, one_mul, Nat.ceil_natCast] at h
    convert h using 1 <;> norm_num [k]
  have hp : (1 - k / 2)^(1024 * 2048) ≤ (2^2048)⁻¹ := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hq _) hblock 2048).trans_eq (by rw [one_div_pow, one_div])
  have hn : averagingTime = (1024 * 2048) * 2 := by norm_num [averagingTime]
  rw [hn, pow_mul, Real.sqrt_sq (pow_nonneg hq _)]
  exact hp

theorem mixing_error_budget : finiteMixingError k epsilon averagingTime ≤ (2^2048)⁻¹ + (2^1640)⁻¹ := by
  have hs : Real.sqrt (2 / k) = 32 := by norm_num [k]
  have hs2 : Real.sqrt 2 ≤ 2 := by exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hc : Real.sqrt 2 * ((averagingTime : ℝ) + 1 + Real.sqrt (2 / k)) * epsilon ≤ (2^1640)⁻¹ := by
    rw [hs]
    have hm := mul_le_mul_of_nonneg_right hs2
      (show 0 ≤ (((averagingTime : ℝ) + 1 + 32) * epsilon) by have := epsilon_pos; positivity)
    have he : 2 * (((averagingTime : ℝ) + 1 + 32) * epsilon) ≤ (2^1640)⁻¹ := by
      norm_num [averagingTime, epsilon]
    nlinarith
  exact add_le_add mixing_decay hc

theorem center_budget :
    2 * finiteMixingError k epsilon averagingTime + 3 * (averagingTime : ℝ) * eta ≤ partitionBudget := by
  have h := mixing_error_budget
  have hn : 2 * ((2^2048 : ℝ)⁻¹ + (2^1640)⁻¹) + 3 * (averagingTime : ℝ) * eta ≤ partitionBudget := by
    rw [partitionBudget_eq]
    norm_num [averagingTime, eta]
  linarith

theorem nu_eq : nu = (2^120)⁻¹ := by norm_num [nu, zeta]

theorem corrected_inclusion_budget : eta + 16 * zeta ≤ nu := by norm_num [eta, zeta, nu]

theorem nu_pos : 0 < nu := by rw [nu_eq]; positivity

theorem nu_le_eighth : nu ≤ 1/8 := by norm_num [nu, zeta]

theorem median_commutation_budget : 128 * Real.sqrt nu + 16 * zeta ≤ (2^52)⁻¹ := by
  have hn : nu = ((2^60 : ℝ)⁻¹)^2 := by norm_num [nu, zeta]
  rw [hn, Real.sqrt_sq (by positivity)]
  norm_num [zeta]

theorem median_concentration_budget :
    (Real.sqrt k)⁻¹ * (2^53)⁻¹ + epsilon + 2 * zeta ≤ (2^48)⁻¹ := by
  have hs : (1/24 : ℝ) ≤ Real.sqrt k :=
    (Real.le_sqrt (by norm_num) k_pos.le).mpr (by norm_num [k])
  have hinv : (Real.sqrt k)⁻¹ ≤ 24 := by
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr k_pos)).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hinv (show 0 ≤ (2^53 : ℝ)⁻¹ by positivity)
  have hb : 24 * (2^53 : ℝ)⁻¹ + epsilon + 2 * zeta ≤ (2^48)⁻¹ := by
    norm_num [epsilon, zeta]
  linarith

theorem corrected_concentration_budget : 83 * nu + (2^48)⁻¹ ≤ (2^47)⁻¹ := by
  norm_num [nu, zeta]

theorem sqrt_last_bound : Real.sqrt ((2^47 : ℝ)⁻¹) ≤ 3 * (2^25)⁻¹ := by
  apply (Real.sqrt_le_iff).mpr
  norm_num

/-- The combined correction and concentration errors fit within the output tolerance. -/
theorem final_error_budget : 64 * nu + 8 * Real.sqrt ((2^47 : ℝ)⁻¹) + 16 * zeta < output := by
  have h := sqrt_last_bound
  have hn : 64 * nu + 8 * (3 * (2^25 : ℝ)⁻¹) + 16 * zeta < output := by norm_num [nu, zeta, output]
  linarith

end PolyCounterexample.NormalizationParameters

namespace PolyCounterexample.Normalization

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

/-- The fully proved finite averaging part of Theorem 4.7, before partition reconstruction. -/
theorem normalization_center_bound {d m : ℕ} [NeZero d] [NeZero m]
    (A B : StarSubalgebra ℂ (CMatrix d)) (V : Fin m → UnitaryMatrix d)
    (hP : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤
        (Real.sqrt NormalizationParameters.k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + NormalizationParameters.epsilon)
    (hcomm : ∀ b : CMatrix d, b ∈ B → matrixOpNorm b ≤ 1 → ∀ j,
      hsNorm ((V j).val * b - b * (V j).val) ≤ NormalizationParameters.epsilon)
    (hV : ∀ j, ConjugateNearInclusion A (V j)⁻¹ NormalizationParameters.eta)
    (z : CMatrix d) (hz : z ∈ starSubalgebraCenter A) (hnz : matrixOpNorm z ≤ 1) :
    hsNorm (expectationResidual (starSubalgebraCenter A) (matrixTraceProjection B z)) ≤ NormalizationParameters.partitionBudget := by
  have hm := finite_mixing_estimate d m B V NormalizationParameters.k NormalizationParameters.epsilon
    NormalizationParameters.k_pos NormalizationParameters.k_le_one NormalizationParameters.epsilon_pos.le hP hcomm
    NormalizationParameters.averagingTime NormalizationParameters.averagingTime_pos
  have he : 0 ≤ finiteMixingError NormalizationParameters.k NormalizationParameters.epsilon NormalizationParameters.averagingTime := by
    unfold finiteMixingError
    have := NormalizationParameters.epsilon_pos
    positivity
  exact (center_invariance_estimate d m A B V NormalizationParameters.averagingTime NormalizationParameters.eta
    (finiteMixingError NormalizationParameters.k NormalizationParameters.epsilon NormalizationParameters.averagingTime)
    NormalizationParameters.averagingTime_pos NormalizationParameters.eta_pos.le he hV hm.1 hm.2 z hz hnz).trans
      NormalizationParameters.center_budget

end PolyCounterexample.Normalization
