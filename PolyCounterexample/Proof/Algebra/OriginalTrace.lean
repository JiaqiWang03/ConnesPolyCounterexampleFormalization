module

public import PolyCounterexample.Proof.Algebra.OriginalObstruction
public import PolyCounterexample.Proof.Algebra.GroupAlgebra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The group trace of the commutator square has the stated value. -/
theorem groupTrace_commutator_square {G : Type*} [Group G] (h w : G)
    (hw : w*w = 1) (hs : h⁻¹*w*h*w ≠ 1) :
    groupTrace (star (groupUnit h*groupUnit w-groupUnit w*groupUnit h) *
      (groupUnit h*groupUnit w-groupUnit w*groupUnit h)) = 2 := by
  have hwi : w⁻¹ = w := (eq_inv_of_mul_eq_one_left hw).symm
  have hi : w*h⁻¹*w*h ≠ 1 := by
    have hi := inv_ne_one.mpr hs
    simpa only [mul_inv_rev, inv_inv, hwi, mul_assoc] using hi
  have hcross₁ : w⁻¹*h⁻¹*(w*h) = w*h⁻¹*w*h := by rw [hwi]; group
  have hcross₂ : h⁻¹*w⁻¹*(h*w) = h⁻¹*w*h*w := by rw [hwi]; group
  simp only [star_sub, star_mul, star_groupUnit, sub_mul, mul_sub, ← map_mul,
    groupTrace_sub, groupTrace_add, hcross₁, hcross₂]
  have hc₁ : w⁻¹*h⁻¹*(h*w) = 1 := by group
  have hc₂ : h⁻¹*w⁻¹*(w*h) = 1 := by group
  simp only [mul_inv_rev]
  rw [hcross₁, hcross₂]
  rw [hc₁, hc₂, map_one, groupTrace_one, groupTrace_groupUnit hi, groupTrace_groupUnit hs]
  norm_num

/-- The first equality of (2.5), at the canonical coefficient trace on ℂ[Γ]. -/
theorem original_signal_trace : groupTrace (groupUnit originalSignal) = 0 :=
  groupTrace_groupUnit originalSignal_ne_one

/-- The second equality of (2.5), at the canonical coefficient trace on ℂ[Γ]. -/
theorem original_commutator_trace :
    groupTrace (star (groupUnit (originalBase (originalZ 1))*groupUnit originalW -
      groupUnit originalW*groupUnit (originalBase (originalZ 1))) *
      (groupUnit (originalBase (originalZ 1))*groupUnit originalW -
        groupUnit originalW*groupUnit (originalBase (originalZ 1)))) = 2 :=
  groupTrace_commutator_square _ _ originalW_square originalSignal_ne_one

end PolyCounterexample.GroupModel
