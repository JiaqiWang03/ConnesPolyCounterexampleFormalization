module

public import PolyCounterexample.Spec.SectionThree
public import PolyCounterexample.Spec.RigidityParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

/-- The strict comparison in `eq:newtolerance`, without expanding either outer power. -/
theorem relationTolerance_lt_blueprint1700 :
    relationTolerance < blueprintReconstructionTolerance 1700 := by
  unfold relationTolerance blueprintReconstructionTolerance J
  apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
  apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  decide

end PolyCounterexample.RigidityParameters
