module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

/-- The scalar polynomial arising in the fifth-order selector estimate. -/
def selectorScalar (t : ℝ) : ℝ := t^2-5*t+5

theorem selectorScalar_factor (t : ℝ) :
    5*(5-t)-selectorScalar t^2 = t*((4-t)*((4-t)-1)^2+2*(4-t)+1) := by
  unfold selectorScalar
  ring

/-- The two scalar bounds used in the fifth-order selector, Lemma A.2. -/
theorem selectorScalar_bounds {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    t*selectorScalar t^2 ≤ 4*selectorScalar t^2 ∧
    t*selectorScalar t^2 ≤ 5*|selectorScalar t-5| := by
  constructor
  · exact mul_le_mul_of_nonneg_right ht4 (sq_nonneg _)
  · have hv : 0 ≤ 4-t := sub_nonneg.mpr ht4
    have hg : 0 ≤ 5*(5-t)-selectorScalar t^2 := by
      rw [selectorScalar_factor]
      positivity
    have ha : selectorScalar t-5 = -(t*(5-t)) := by unfold selectorScalar; ring
    have hprod : 0 ≤ t*(5-t) := mul_nonneg ht (by linarith)
    rw [ha,abs_neg,abs_of_nonneg hprod]
    nlinarith [mul_nonneg ht hg]

end PolyCounterexample.Quartic
