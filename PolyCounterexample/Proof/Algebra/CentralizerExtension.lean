module

public import PolyCounterexample.Spec.CentralizerExtension
public import PolyCounterexample.Proof.Algebra.AmalgamCommutator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The order-two generator squares to one. -/
theorem c2Generator_square : c2Generator * c2Generator = 1 := by decide

/-- The order-two generator is nontrivial. -/
theorem c2Generator_ne_one : c2Generator ≠ 1 := by decide

namespace CentralizerExtension

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The canonical inclusion into the centralizer extension is injective. -/
theorem inclusion_injective (b : Bool) : Function.Injective (inclusion H b) := by
  cases b with
  | false => exact Subtype.val_injective
  | true => intro x y h; exact congrArg Prod.fst h

/-- The base-group embedding into the centralizer extension is injective. -/
theorem base_injective : Function.Injective (base H) :=
  Monoid.PushoutI.of_injective (inclusion_injective H) false

/-- The auxiliary-group embedding into the centralizer extension is injective. -/
theorem other_injective : Function.Injective (other H) :=
  Monoid.PushoutI.of_injective (inclusion_injective H) true

/-- The two canonical views of the identified subgroup agree in the centralizer extension. -/
theorem identified (h : H) : base H h.val = other H (h,1) :=
  (Monoid.PushoutI.of_apply_eq_base (inclusion H) false h).trans
    (Monoid.PushoutI.of_apply_eq_base (inclusion H) true h).symm

/-- The reflection generator squares to one. -/
theorem reflection_square : reflection H * reflection H = 1 := by
  rw [reflection, ← map_mul]
  have h : ((1,c2Generator) : H × C2)* (1,c2Generator) = 1 := by
    ext <;> simp [c2Generator_square]
  rw [h, map_one]

/-- The reflection generator commutes with the centralizer subgroup. -/
theorem reflection_commutes (h : H) : Commute (reflection H) (base H h.val) := by
  rw [identified]
  change other H (1,c2Generator) * other H (h,1) = other H (h,1) * other H (1,c2Generator)
  rw [← map_mul, ← map_mul]
  congr 1
  ext <;> simp

/-- The adjoined reflection fails to commute with every base element outside H. -/
theorem commutator_ne_one {k : G} (hk : k ∉ H) :
    base H k * reflection H * (base H k)⁻¹ * (reflection H)⁻¹ ≠ 1 := by
  apply amalgam_commutator_ne_one (inclusion H) false true (by decide) k (1,c2Generator)
  · rintro ⟨h,he⟩
    change h.val = k at he
    exact hk (he ▸ h.property)
  · rintro ⟨h,he⟩
    exact c2Generator_ne_one (congrArg Prod.snd he).symm
  · exact inclusion_injective H

/-- The paper's signal remains nontrivial when k is an inverse-conjugated root. -/
theorem signal_ne_one {u h : G} (hk : u⁻¹*h*u ∉ H) :
    (base H h)⁻¹ * (base H u*reflection H*(base H u)⁻¹) * base H h *
      (base H u*reflection H*(base H u)⁻¹) ≠ 1 := by
  have hv : (reflection H)⁻¹ = reflection H :=
    (eq_inv_of_mul_eq_one_left (reflection_square H)).symm
  have hki : (u⁻¹*h*u)⁻¹ ∉ H := fun he => hk (H.inv_mem_iff.mp he)
  have hn := commutator_ne_one H hki
  intro he
  apply hn
  rw [map_inv, map_mul, map_mul, map_inv, hv]
  calc
    _ = (base H u)⁻¹ *
      ((base H h)⁻¹ * (base H u*reflection H*(base H u)⁻¹) * base H h *
        (base H u*reflection H*(base H u)⁻¹)) * base H u := by group
    _ = 1 := by rw [he]; simp

end CentralizerExtension

end PolyCounterexample.GroupModel
