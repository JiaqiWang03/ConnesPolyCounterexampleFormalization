module

public import PolyCounterexample.Proof.Algebra.EnlargedSubgroup
public import PolyCounterexample.Proof.Algebra.OriginalTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- Γ′ = G′ *_H′ (H′ × C₂), the first amalgam in the six-coordinate construction. -/
abbrev EnlargedGamma := CentralizerExtension.Extension enlargedH

/-- The canonical embedding of the enlarged base group into its centralizer extension. -/
def enlargedBase : EnlargedBaseGroup →* EnlargedGamma := CentralizerExtension.base enlargedH

/-- The new reflection generator of the enlarged centralizer extension. -/
def enlargedV : EnlargedGamma := CentralizerExtension.reflection enlargedH

/-- The conjugate of the new reflection by the enlarged shear. -/
def enlargedW : EnlargedGamma := enlargedBase enlargedU * enlargedV * (enlargedBase enlargedU)⁻¹

/-- The signal word built from the enlarged reflection and shear. -/
def enlargedSignal : EnlargedGamma :=
  (enlargedBase (enlargedZ 1))⁻¹ * enlargedW * enlargedBase (enlargedZ 1) * enlargedW

/-- The enlarged base embedding into the centralizer extension is injective. -/
theorem enlargedBase_injective : Function.Injective enlargedBase :=
  CentralizerExtension.base_injective enlargedH

/-- The enlarged reflection squares to one. -/
theorem enlargedV_square : enlargedV*enlargedV = 1 := CentralizerExtension.reflection_square enlargedH

/-- The enlarged reflection commutes with the designated centralizer elements. -/
theorem enlargedV_commutes {g : EnlargedBaseGroup} (hg : g ∈ enlargedH) :
    Commute enlargedV (enlargedBase g) := CentralizerExtension.reflection_commutes enlargedH ⟨g,hg⟩

/-- The conjugated enlarged reflection squares to one. -/
theorem enlargedW_square : enlargedW*enlargedW = 1 := by
  calc
    _ = enlargedBase enlargedU * (enlargedV*enlargedV) * (enlargedBase enlargedU)⁻¹ := by
      dsimp only [enlargedW]
      group
    _ = 1 := by rw [enlargedV_square]; simp

/-- Direct normal-form nontriviality in Γ′ from the negative Laurent exponent. -/
theorem enlargedSignal_ne_one : enlargedSignal ≠ 1 :=
  CentralizerExtension.signal_ne_one enlargedH enlarged_backward_not_mem

/-- The enlarged signal has the required negative group trace. -/
theorem enlarged_signal_trace : groupTrace (groupUnit enlargedSignal) = 0 :=
  groupTrace_groupUnit enlargedSignal_ne_one

/-- The enlarged commutator has zero group trace. -/
theorem enlarged_commutator_trace :
    groupTrace (star (groupUnit (enlargedBase (enlargedZ 1))*groupUnit enlargedW -
      groupUnit enlargedW*groupUnit (enlargedBase (enlargedZ 1))) *
      (groupUnit (enlargedBase (enlargedZ 1))*groupUnit enlargedW -
        groupUnit enlargedW*groupUnit (enlargedBase (enlargedZ 1)))) = 2 :=
  groupTrace_commutator_square _ _ enlargedW_square enlargedSignal_ne_one

end PolyCounterexample.GroupModel
