module

public import PolyCounterexample.Proof.Rigidity.ToleranceBudget
import Mathlib.Tactic

@[expose] public noncomputable section
set_option exponentiation.threshold 4096

namespace PolyCounterexample.RigidityParameters

/-- The algebraic approximation errors fit the normalization budget. -/
theorem algebra_error_budget : AlgebraErrorBudget := by
  constructor
  · norm_num [zetaAlg, NormalizationParameters.epsilon]
  · intro m lam C h
    have hm : (m : ℝ) ≤ 400 := by
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    have hs : Real.sqrt (m : ℝ) ≤ 20 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
    have hp := mul_le_mul_of_nonneg_right hs zetaAlg_pos.le
    have hb : 120 * zetaAlg ≤ NormalizationParameters.epsilon := by
      norm_num [zetaAlg, NormalizationParameters.epsilon]
    nlinarith

end PolyCounterexample.RigidityParameters
