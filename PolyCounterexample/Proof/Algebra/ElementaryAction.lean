module

public import PolyCounterexample.Proof.Algebra.PolynomialSubgroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- Integral exponent substitutions preserve the actual elementary Laurent group. -/
def elementaryAction (A : IntegralGroup) : MulAut LaurentEL where
  toFun g := ⟨matrixAction A g.val, elementary_map (ringAction A).toRingHom g.property⟩
  invFun g := ⟨matrixAction A⁻¹ g.val, elementary_map (ringAction A⁻¹).toRingHom g.property⟩
  left_inv g := by
    apply Subtype.ext
    change semidirectAction A⁻¹ (semidirectAction A g.val) = g.val
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  right_inv g := by
    apply Subtype.ext
    change semidirectAction A (semidirectAction A⁻¹ g.val) = g.val
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  map_mul' g h := Subtype.ext ((matrixAction A).map_mul g.val h.val)

/-- The integral-matrix action as a homomorphism into automorphisms. -/
def elementaryActionHom : IntegralGroup →* MulAut LaurentEL where
  toFun := elementaryAction
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    change semidirectAction 1 g.val = g.val
    rw [map_one, MulAut.one_apply]
  map_mul' A B := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    change semidirectAction (A*B) g.val = semidirectAction A (semidirectAction B g.val)
    rw [map_mul, MulAut.mul_apply]

/-- EL₃ of the Laurent ring, extended by all invertible integral exponent substitutions. -/
abbrev LinearExtension := LaurentEL ⋊[elementaryActionHom] IntegralGroup

/-- The SL₃ action in the original group G from (1.8). -/
def specialActionHom : Matrix.SpecialLinearGroup Axis ℤ →* MulAut LaurentEL :=
  elementaryActionHom.comp Matrix.SpecialLinearGroup.toGL

/-- The original semidirect-product base group. -/
abbrev OriginalBaseGroup := LaurentEL ⋊[specialActionHom] Matrix.SpecialLinearGroup Axis ℤ

/-- The inclusion of the polynomial subgroup into elementary Laurent matrices. -/
def polynomialInEL : polynomialSubgroup →* LaurentEL :=
  { toFun := fun h => ⟨h.val, polynomialSubgroup_le h.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

/-- The inclusion of the polynomial subgroup into elementary matrices is injective. -/
theorem polynomialInEL_injective : Function.Injective polynomialInEL := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun g : LaurentEL => g.val) h

/-- The inclusion of the polynomial subgroup into the original base group. -/
def originalPolynomialHom : polynomialSubgroup →* OriginalBaseGroup :=
  SemidirectProduct.inl.comp polynomialInEL

/-- The inclusion of the polynomial subgroup into the original base is injective. -/
theorem originalPolynomialHom_injective : Function.Injective originalPolynomialHom :=
  SemidirectProduct.inl_injective.comp polynomialInEL_injective

/-- The designated polynomial subgroup of the original base group. -/
def originalH : Subgroup OriginalBaseGroup := originalPolynomialHom.range

/-- The shear matrix used to define the original involution pair. -/
def originalShear : Matrix.SpecialLinearGroup Axis ℤ :=
  ⟨(integralShear root12).val, Matrix.det_transvection_of_ne _ _ root12.property 1⟩

/-- The original shear has the stated underlying general linear matrix. -/
theorem originalShear_toGL : Matrix.SpecialLinearGroup.toGL originalShear = integralShear root12 := by
  apply Units.ext
  rfl

/-- The original shear viewed as an element of the base group. -/
def originalU : OriginalBaseGroup := SemidirectProduct.inr originalShear

/-- The axis-indexed elementary Laurent matrix in the polynomial subgroup. -/
def zInEL (i : Axis) : LaurentEL := ⟨zMatrix i, polynomialSubgroup_le (zMatrix_mem i)⟩

/-- The axis-indexed elementary matrix viewed in the original base group. -/
def originalZ (i : Axis) : OriginalBaseGroup := SemidirectProduct.inl (zInEL i)

/-- Each original axis root belongs to the designated subgroup. -/
theorem originalZ_mem (i : Axis) : originalZ i ∈ originalH :=
  ⟨⟨zMatrix i,zMatrix_mem i⟩,rfl⟩

/-- The backward relation identifies the required original base-group element. -/
theorem original_backward_left :
    (originalU⁻¹ * originalZ 1 * originalU).left.val = backwardMatrix := by
  have h : originalU⁻¹ * originalZ 1 * originalU =
      SemidirectProduct.inl (specialActionHom originalShear⁻¹ (zInEL 1)) := by
    rw [originalU, originalZ, ← map_inv]
    simpa only [inv_inv] using
      (SemidirectProduct.inl_aut (φ := specialActionHom) originalShear⁻¹ (zInEL 1)).symm
  rw [h]
  change matrixAction (Matrix.SpecialLinearGroup.toGL originalShear⁻¹) (zMatrix 1) = _
  rw [map_inv, originalShear_toGL, inverse_shear_z2]

/-- The backward obstruction element does not belong to the designated subgroup. -/
theorem original_backward_not_mem : originalU⁻¹ * originalZ 1 * originalU ∉ originalH := by
  rintro ⟨h,he⟩
  apply backwardMatrix_not_mem
  have he' := congrArg (fun g : OriginalBaseGroup => g.left.val) he
  rw [original_backward_left] at he'
  exact he' ▸ h.property

end PolyCounterexample.GroupModel
