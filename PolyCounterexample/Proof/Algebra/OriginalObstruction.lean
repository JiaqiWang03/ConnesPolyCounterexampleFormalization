module

public import PolyCounterexample.Proof.Algebra.ElementaryAction
public import PolyCounterexample.Proof.Algebra.CentralizerExtension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- Γ = G *_H (H × C₂), with G = EL₃(F₅[ξ₁±¹,ξ₂±¹,ξ₃±¹]) ⋊ SL₃(ℤ). -/
abbrev OriginalGamma := CentralizerExtension.Extension originalH

/-- The canonical embedding of the original base group into its centralizer extension. -/
def originalBase : OriginalBaseGroup →* OriginalGamma := CentralizerExtension.base originalH

/-- The new reflection generator of the original centralizer extension. -/
def originalV : OriginalGamma := CentralizerExtension.reflection originalH

/-- The conjugate of the original reflection by the original shear. -/
def originalW : OriginalGamma := originalBase originalU * originalV * (originalBase originalU)⁻¹

/-- The signal word built from the original reflection and shear. -/
def originalSignal : OriginalGamma :=
  (originalBase (originalZ 1))⁻¹ * originalW * originalBase (originalZ 1) * originalW

/-- The original base embedding into the centralizer extension is injective. -/
theorem originalBase_injective : Function.Injective originalBase :=
  CentralizerExtension.base_injective originalH

/-- The original reflection squares to one. -/
theorem originalV_square : originalV * originalV = 1 :=
  CentralizerExtension.reflection_square originalH

/-- The original reflection commutes with every original axis root. -/
theorem originalV_commutes_z (i : ThomGame.Compressor.Axis) :
    Commute originalV (originalBase (originalZ i)) :=
  CentralizerExtension.reflection_commutes originalH ⟨originalZ i,originalZ_mem i⟩

/-- The conjugated original reflection squares to the identity. -/
theorem originalW_square : originalW * originalW = 1 := by
  calc
    _ = originalBase originalU * (originalV*originalV) * (originalBase originalU)⁻¹ := by
      dsimp only [originalW]
      group
    _ = 1 := by rw [originalV_square]; simp

/-- The nonidentity assertion underlying equation (2.5), proved in the specified original Γ. -/
theorem originalSignal_ne_one : originalSignal ≠ 1 :=
  CentralizerExtension.signal_ne_one originalH original_backward_not_mem

end PolyCounterexample.GroupModel
