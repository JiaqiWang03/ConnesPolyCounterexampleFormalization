module

public import PolyCounterexample.Proof.Algebra.ThetaAction
public import PolyCounterexample.Proof.Algebra.PermutationAction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The embedded H ⋊ S₃, specified by its two components. -/
def linearH : Subgroup LinearExtension where
  carrier g := g.left.val ∈ polynomialSubgroup ∧ g.right ∈ permutationIntegral.range
  one_mem' := ⟨polynomialSubgroup.one_mem,permutationIntegral.range.one_mem⟩
  mul_mem' := by
    intro g h hg hh
    constructor
    · obtain ⟨σ,hσ⟩ := hg.2
      change g.left.val * matrixAction g.right h.left.val ∈ polynomialSubgroup
      rw [← hσ]
      exact polynomialSubgroup.mul_mem hg.1 (permutation_mem_polynomial σ hh.1)
    · exact permutationIntegral.range.mul_mem hg.2 hh.2
  inv_mem' := by
    intro g hg
    constructor
    · obtain ⟨σ,hσ⟩ := hg.2
      change matrixAction g.right⁻¹ g.left.val⁻¹ ∈ polynomialSubgroup
      rw [← hσ, ← map_inv]
      exact permutation_mem_polynomial σ⁻¹ (polynomialSubgroup.inv_mem hg.1)
    · exact permutationIntegral.range.inv_mem hg.2

/-- The linear reflection preserves the lifted polynomial subgroup. -/
theorem thetaLinear_mem_linearH {g : LinearExtension} (hg : g ∈ linearH) :
    thetaLinear g ∈ linearH := ⟨theta_mem_polynomial hg.1,hg.2⟩

/-- The order-two reflection action preserves the lifted polynomial subgroup. -/
theorem c2Action_mem_linearH (c : C2) {g : LinearExtension} (hg : g ∈ linearH) :
    c2Action thetaLinear thetaLinear_square c g ∈ linearH := by
  by_cases hc : c = 1
  · simpa only [c2Action, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_left hc, MulAut.one_apply] using hg
  · simpa only [c2Action, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hc] using thetaLinear_mem_linearH hg

/-- The embedded H′ = (H ⋊ S₃) ⋊ ⟨ϑ⟩ in the specified G′. -/
def enlargedH : Subgroup EnlargedBaseGroup where
  carrier g := g.left ∈ linearH
  one_mem' := linearH.one_mem
  mul_mem' hg hh := linearH.mul_mem hg (c2Action_mem_linearH _ hh)
  inv_mem' hg := c2Action_mem_linearH _ (linearH.inv_mem hg)

/-- The embedding of elementary Laurent matrices into the enlarged base group. -/
def enlargedELHom : LaurentEL →* EnlargedBaseGroup := linearInEnlarged.comp SemidirectProduct.inl

/-- The embedding of integral matrices into the enlarged base group. -/
def enlargedIntegralHom : IntegralGroup →* EnlargedBaseGroup := linearInEnlarged.comp SemidirectProduct.inr

/-- The shear element in the enlarged base group. -/
def enlargedU : EnlargedBaseGroup := enlargedIntegralHom (integralShear root12)

/-- The axis-indexed elementary elements in the enlarged base group. -/
def enlargedZ (i : Axis) : EnlargedBaseGroup := enlargedELHom (zInEL i)

/-- Each enlarged axis root belongs to the designated subgroup. -/
theorem enlargedZ_mem (i : Axis) : enlargedZ i ∈ enlargedH :=
  ⟨zMatrix_mem i,permutationIntegral.range.one_mem⟩

/-- The designated integral permutation belongs to the enlarged subgroup. -/
theorem enlargedPermutation_mem (σ : Equiv.Perm Axis) :
    enlargedIntegralHom (permutationIntegral σ) ∈ enlargedH :=
  ⟨polynomialSubgroup.one_mem,⟨σ,rfl⟩⟩

/-- The reflection generator belongs to the enlarged subgroup. -/
theorem thetaElement_mem : thetaElement ∈ enlargedH := linearH.one_mem

/-- The backward relation identifies the required enlarged base-group element. -/
theorem enlarged_backward_left :
    (enlargedU⁻¹*enlargedZ 1*enlargedU).left.left.val = backwardMatrix := by
  have he : enlargedU⁻¹*enlargedZ 1*enlargedU =
      enlargedELHom (elementaryAction (integralShear root12)⁻¹ (zInEL 1)) := by
    change (linearInEnlarged (SemidirectProduct.inr (integralShear root12)))⁻¹ *
      linearInEnlarged (SemidirectProduct.inl (zInEL 1)) *
      linearInEnlarged (SemidirectProduct.inr (integralShear root12)) = _
    rw [← map_inv, ← map_mul, ← map_mul]
    apply congrArg linearInEnlarged
    rw [← map_inv]
    apply SemidirectProduct.ext
    · change (1 : LaurentEL) * elementaryAction ((integralShear root12)⁻¹) (zInEL 1) *
        elementaryAction ((integralShear root12)⁻¹*1) 1 = _
      simp
    · simp
  rw [he]
  exact inverse_shear_z2

/-- The direct normal-form obstruction in G′: no embedding Γ → Γ′ is used. -/
theorem enlarged_backward_not_mem : enlargedU⁻¹*enlargedZ 1*enlargedU ∉ enlargedH := by
  intro he
  have h := he.1
  rw [enlarged_backward_left] at h
  exact backwardMatrix_not_mem h

end PolyCounterexample.GroupModel
