module

public import PolyCounterexample.Proof.Algebra.GluingEmbedding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The abstract gluing group has exactly the subgroup ⟨H₀,q₀⟩ as its image in Γ′. -/
theorem gluingToGamma_range : gluingToGamma.range =
    Subgroup.closure (Set.range threeRootInGamma ∪ {qGamma}) := by
  let K := Subgroup.closure (Set.range threeRootInGamma ∪ {qGamma})
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    have hc : g.right = 1 ∨ g.right = c2Generator := by
      have classify : ∀ z : C2, z = 1 ∨ z = c2Generator := by decide
      exact classify g.right
    have hleft : threeRootInGamma g.left ∈ K := Subgroup.subset_closure (Or.inl ⟨g.left,rfl⟩)
    have hq : qGamma ∈ K := Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
    have he : gluingToGamma g =
        threeRootInGamma g.left * enlargedBase (qBaseHom g.right) := by
      change enlargedBase (gluingToBase g) = _
      rw [gluingToBase_apply, map_mul]
      rfl
    rw [he]
    rcases hc with hc | hc
    · rw [hc,map_one,map_one,mul_one]; exact hleft
    · rw [hc,qBaseHom,c2Action_generator]
      exact K.mul_mem hleft hq
  · apply (Subgroup.closure_le (K := gluingToGamma.range)).mpr
    intro g hg
    rcases hg with ⟨h,rfl⟩ | h
    · exact ⟨SemidirectProduct.inl h,gluingToGamma_inl h⟩
    · have he : g = qGamma := Set.mem_singleton_iff.mp h
      rw [he]
      exact ⟨SemidirectProduct.inr c2Generator,gluingToGamma_reflection⟩

end PolyCounterexample.GroupModel
