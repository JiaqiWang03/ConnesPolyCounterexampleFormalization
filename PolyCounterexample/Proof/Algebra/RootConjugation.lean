module

public import PolyCounterexample.Proof.Algebra.GroupCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- Integral conjugation acts on elementary roots through the matrix action. -/
theorem integral_conjugate_root (A : IntegralGroup) (g : LaurentEL) :
    integralInGamma A * rootInGamma g * (integralInGamma A)⁻¹ =
      rootInGamma (elementaryAction A g) := by
  change enlargedBase (enlargedIntegralHom A) * enlargedBase (enlargedELHom g) *
    (enlargedBase (enlargedIntegralHom A))⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul,integral_conjugate_enlarged]
  rfl

/-- Integral permutation conjugation permutes the enlarged axis roots. -/
theorem permutationGamma_z (σ : Equiv.Perm Axis) (i : Axis) :
    integralInGamma (permutationIntegral σ)*zGamma i*(integralInGamma (permutationIntegral σ))⁻¹ =
      zGamma (σ i) := by
  rw [zGamma,integral_conjugate_root]
  exact congrArg rootInGamma (Subtype.ext (permutation_z σ i))

/-- The enlarged axis cycle sends the first root to the second. -/
theorem cycleGamma_z0 : cycleGamma*zGamma 0*cycleGamma⁻¹ = zGamma 1 :=
  permutationGamma_z cyclePermutation 0

/-- The inverse axis cycle sends the first root to the third. -/
theorem cycleGamma_inv_z0 : cycleGamma⁻¹*zGamma 0*cycleGamma = zGamma 2 := by
  have h := permutationGamma_z cyclePermutation⁻¹ 0
  rw [map_inv,map_inv,inv_inv] at h
  exact h

/-- The first principal root matrix bundled as an elementary Laurent matrix. -/
def xInEL : LaurentEL := ⟨xMatrix,polynomialSubgroup_le xMatrix_mem⟩

/-- The first principal root matrix viewed in the enlarged group. -/
def xGamma : EnlargedGamma := rootInGamma xInEL

/-- The `Lambda` generator `lambdaX` is the image of `xGamma`. -/
theorem lambdaX_eq : lambdaX = gammaInLambda xGamma := rfl

/-- Integral conjugation fixes the first principal enlarged root. -/
theorem integral_conjugate_x (A : IntegralGroup) :
    integralInGamma A*xGamma*(integralInGamma A)⁻¹ = xGamma := by
  rw [xGamma,integral_conjugate_root]
  apply congrArg rootInGamma
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ringAction A).toRingHom (elem root12 1) = elem root12 1
  rw [map_elem,map_one]

/-- The enlarged reflection commutes with the first principal root. -/
theorem vGamma_commutes_x : Commute enlargedV xGamma :=
  enlargedV_commutes ⟨xMatrix_mem,permutationIntegral.range.one_mem⟩

/-- The reflected cycle coordinate commutes with the first principal root. -/
theorem tGamma_commutes_x : Commute tGamma xGamma := by
  have hc : Commute cycleGamma xGamma := by
    exact (mul_inv_eq_iff_eq_mul.mp (integral_conjugate_x (permutationIntegral cyclePermutation)))
  exact (hc.pow_left 2).mul_left vGamma_commutes_x

/-- The principal shear commutes with the first principal root. -/
theorem aGamma_commutes_x : Commute aGamma xGamma :=
  mul_inv_eq_iff_eq_mul.mp (integral_conjugate_x (integralShear root12))

/-- Every enlarged axis root has fifth power one. -/
theorem zGamma_fifth (i : Axis) : zGamma i^5 = 1 := by
  rw [zGamma,← map_pow]
  have h : zInEL i^5 = 1 := by
    apply Subtype.ext
    change elem root31 (xi i)^5 = 1
    rw [elem_pow,five_nsmul,elem_zero]
  rw [h,map_one]

/-- Conjugation by the principal shear transforms the first root as required. -/
theorem aGamma_conjugate_z0 : aGamma*zGamma 0*aGamma⁻¹ = zGamma 0 := by
  rw [aGamma,zGamma,integral_conjugate_root]
  apply congrArg rootInGamma
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ringAction (integralShear root12)).toRingHom
    (elem root31 (xi 0)) = elem root31 (xi 0)
  rw [map_elem]
  congr 1
  exact shear_coefficient root12 true true 0

/-- Conjugation by the principal shear transforms the third root as required. -/
theorem aGamma_conjugate_z3 : aGamma*zGamma 2*aGamma⁻¹ = zGamma 2 := by
  rw [aGamma,zGamma,integral_conjugate_root]
  apply congrArg rootInGamma
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ringAction (integralShear root12)).toRingHom
    (elem root31 (xi 2)) = elem root31 (xi 2)
  rw [map_elem]
  congr 1
  exact shear_coefficient root12 true true 2

end PolyCounterexample.GroupModel
