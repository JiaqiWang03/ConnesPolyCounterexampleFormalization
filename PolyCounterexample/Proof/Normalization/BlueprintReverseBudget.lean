module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint

/-- The last inequality of `eq:reverseledger`, with the manuscript's fixed t = 20. -/
theorem reverseLedger : let ζ := ((2 : ℝ)^60)⁻¹
    2 * Real.sqrt ((32 * ζ)^2 + 2^15 * ζ) + 16 * ζ ≤ ((2 : ℝ)^20)⁻¹ := by
  dsimp only
  have hr : Real.sqrt ((32 * ((2 : ℝ)^60)⁻¹)^2 + 2^15 * ((2 : ℝ)^60)⁻¹) ≤
      ((2 : ℝ)^22)⁻¹ := by
    apply (Real.sqrt_le_iff).2
    constructor <;> norm_num
  linarith [show 2 * ((2 : ℝ)^22)⁻¹ + 16 * ((2 : ℝ)^60)⁻¹ ≤ ((2 : ℝ)^20)⁻¹ by norm_num]

end PolyCounterexample.Blueprint
