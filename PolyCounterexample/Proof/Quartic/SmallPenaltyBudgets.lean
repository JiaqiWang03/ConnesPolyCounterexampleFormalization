module

public import PolyCounterexample.Proof.Rigidity.SmallPenaltyBudgets
public import PolyCounterexample.Proof.Quartic.LargePenalty
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem quartic_penalty_scale :
    (omegaFlat : ℝ)*RigidityParameters.relationTolerance^4 = 7*(2:ℝ)^126 := by
  have h : (2:ℝ)^J ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [omegaFlat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,RigidityParameters.relationTolerance]
  rw [pow_add,Nat.mul_comm 4 J,pow_mul]
  field_simp

/-- The strict small-penalty budget holds at zero as well. All large scales
remain symbolic; only the fixed small exponents are normalized. -/
theorem small_quartic_fourth_root {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (omegaFlat:ℝ)*ρ < 4) :
    (2:ℝ)^30*Real.sqrt (Real.sqrt ρ) < RigidityParameters.relationTolerance/2 := by
  have hδ := Rounding.relation_tolerance_pos_le_one.1
  have h := mul_lt_mul_of_pos_right hsmall (pow_pos hδ 4)
  have he : ((omegaFlat:ℝ)*ρ)*RigidityParameters.relationTolerance^4 = 7*(2:ℝ)^126*ρ := by
    calc
      _ = ((omegaFlat:ℝ)*RigidityParameters.relationTolerance^4)*ρ := by ring
      _ = _ := by rw [quartic_penalty_scale]
  rw [he] at h
  have hroot : (Real.sqrt (Real.sqrt ρ))^4 = ρ := by
    rw [show (Real.sqrt (Real.sqrt ρ))^4 = ((Real.sqrt (Real.sqrt ρ))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg ρ),Real.sq_sqrt hρ]
  have hp : ((2:ℝ)^31*Real.sqrt (Real.sqrt ρ))^4 < RigidityParameters.relationTolerance^4 := by
    rw [mul_pow,hroot]
    norm_num at h ⊢
    nlinarith only [h,hρ]
  have hb := lt_of_pow_lt_pow_left₀ 4 hδ.le hp
  norm_num at hb ⊢
  linarith

/-- The small-penalty hypothesis gives an explicit upper bound on `ρ`. -/
theorem small_quartic_rho {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (omegaFlat:ℝ)*ρ < 4) :
    ρ < (2:ℝ)^(-124 : ℤ) := by
  have hs := small_quartic_fourth_root hρ hsmall
  have hδ1 := Rounding.relation_tolerance_pos_le_one.2
  have hr : Real.sqrt (Real.sqrt ρ) < (2:ℝ)^(-31 : ℤ) := by
    norm_num at hs ⊢
    linarith
  have hp := pow_lt_pow_left₀ hr (Real.sqrt_nonneg _) (by decide : (4:ℕ) ≠ 0)
  have he : (Real.sqrt (Real.sqrt ρ))^4 = ρ := by
    rw [show (Real.sqrt (Real.sqrt ρ))^4 = ((Real.sqrt (Real.sqrt ρ))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg ρ),Real.sq_sqrt hρ]
  rw [he] at hp
  norm_num at hp ⊢
  exact hp

/-- The reflection output and all small-penalty rounding errors fit within the trace margin. -/
theorem small_quartic_signal_budget {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (omegaFlat:ℝ)*ρ < 4) :
    (5*NormalizationParameters.output)^2+(2:ℝ)^16*Real.sqrt ρ+1024*ρ < (1/4:ℝ) := by
  have hr := small_quartic_rho hρ hsmall
  have hs : Real.sqrt ρ < (2:ℝ)^(-62 : ℤ) := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hρ]
    norm_num at hr ⊢
    exact hr
  norm_num [NormalizationParameters.output] at hr hs ⊢
  linarith

end PolyCounterexample.Quartic
