module

public import PolyCounterexample.Spec.RigidityParameters
public import PolyCounterexample.Proof.Algebra.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

/-- The dyadic penalty normalization simplifies to `2^54`. -/
theorem dyadic_penalty_scale (j : ℕ) :
    (2:ℝ)^(2*j+54)*((2:ℝ)^j)⁻¹^2 = (2:ℝ)^54 := by
  have h : (2:ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_add, Nat.mul_comm 2 j, pow_mul]
  field_simp

/-- The literal penalty scale times squared relation tolerance equals `2^54`. -/
theorem penalty_scale : (M:ℝ)*RigidityParameters.relationTolerance^2 = (2:ℝ)^54 := by
  have hm : (M:ℝ) = (2:ℝ)^(2*J+54) := by simp only [M, Int.cast_pow, Int.cast_ofNat]
  rw [hm, RigidityParameters.relationTolerance]
  exact dyadic_penalty_scale J

/-- The relation tolerance is positive and at most one. -/
theorem relation_tolerance_pos_le_one :
    0 < RigidityParameters.relationTolerance ∧ RigidityParameters.relationTolerance ≤ 1 := by
  unfold RigidityParameters.relationTolerance
  refine ⟨by positivity, ?_⟩
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- A small total penalty implies a correspondingly small square-root penalty. -/
theorem small_penalty_sqrt {m δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hscale : m*δ^2 = (2:ℝ)^54) (hsmall : m*ρ < 4) :
    Real.sqrt ρ < δ/(2:ℝ)^26 := by
  have h := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hδ)
  have he : (m*ρ)*δ^2 = (2:ℝ)^54*ρ := by
    calc
      _ = (m*δ^2)*ρ := by ring
      _ = _ := by rw [hscale]
  rw [he] at h
  have hs := Real.sq_sqrt hρ
  have hsn := Real.sqrt_nonneg ρ
  norm_num at h ⊢
  nlinarith

/-- Small penalties fit both the relation-tolerance and reflection-signal budgets. -/
theorem small_penalty_budgets {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (M:ℝ)*ρ < 4) :
    3*(2:ℝ)^13*(793*Real.sqrt ρ) < RigidityParameters.relationTolerance/2 ∧
    (5*NormalizationParameters.output)^2+792*Real.sqrt ρ < (1/4:ℝ) := by
  obtain ⟨hδ,hδ1⟩ := relation_tolerance_pos_le_one
  have hs := small_penalty_sqrt hδ hρ penalty_scale hsmall
  have hsn := Real.sqrt_nonneg ρ
  have he : 3*(2:ℝ)^13*793 ≤ (2:ℝ)^25 := by norm_num
  constructor
  · have hm := mul_le_mul_of_nonneg_right he hsn
    norm_num at hm hs ⊢
    nlinarith
  · have hhalf : Real.sqrt ρ < (1:ℝ)/(2:ℝ)^26 := hs.trans_le
      (div_le_div_of_nonneg_right hδ1 (by positivity))
    norm_num [NormalizationParameters.output] at hhalf ⊢
    linarith

end PolyCounterexample.Rounding
