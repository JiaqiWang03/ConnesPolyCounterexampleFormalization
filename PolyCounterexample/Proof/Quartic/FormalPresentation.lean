module

public import PolyCounterexample.Spec.QuarticFormal
public import PolyCounterexample.Proof.Quartic.FormalExpansion
public import PolyCounterexample.Proof.Quartic.FormalCoefficientBound
public import PolyCounterexample.Proof.Quartic.FormalDegree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem formalCoefficientBound_value :
    (formalCoefficientBound:ℝ) = 3+(4930/7:ℝ)*(omegaFlat:ℝ) := by
  simp only [formalCoefficientBound,omegaFlat,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

theorem formalCoefficientBound_pos : 0 < formalCoefficientBound := by
  unfold formalCoefficientBound
  positivity

/-- Package the expansion, degree, positivity, and coefficient bound of the formal quartic. -/
theorem quartic_formal_presentation : QuarticFormalPresentation :=
  ⟨formal_expansion_fFlat,formalFFlat_degree,formalCoefficientBound_pos,
    formalCoefficientBound_value,formal_coefficient_bound⟩

end PolyCounterexample.Quartic
