module

public import PolyCounterexample.Proof.Algebra.EnlargedObstruction
public import PolyCounterexample.Proof.Algebra.ThreeRootAction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.LaurentModel

/-- The transposition exchanging the second and third axis coordinates. -/
def exponentSwap : Equiv.Perm Axis := Equiv.swap 1 2

/-- The axis transposition squares to the identity. -/
theorem exponentSwap_square : exponentSwap*exponentSwap = 1 := by decide

/-- The axis transposition fixes the first coordinate. -/
theorem exponentSwap_zero : exponentSwap 0 = 0 := by decide

/-- The common reflection in the enlarged base group. -/
def qBase : EnlargedBaseGroup := thetaElement * enlargedIntegralHom (permutationIntegral exponentSwap)

/-- The common reflection viewed in the enlarged group. -/
def qGamma : EnlargedGamma := enlargedBase qBase

/-- The linear reflection acts on integral matrices through the axis transposition. -/
theorem thetaLinear_integral (A : IntegralGroup) :
    thetaLinear (SemidirectProduct.inr A) = SemidirectProduct.inr A := by
  apply SemidirectProduct.ext
  · exact map_one thetaEL
  · rfl

/-- The reflection commutes with integral elements fixed by the axis transposition. -/
theorem thetaElement_commutes_integral (A : IntegralGroup) :
    Commute thetaElement (enlargedIntegralHom A) := by
  have h := thetaElement_conjugate (SemidirectProduct.inr A)
  rw [thetaLinear_integral] at h
  exact (mul_inv_eq_iff_eq_mul.mp h)

/-- The common base reflection squares to one. -/
theorem qBase_square : qBase*qBase = 1 := by
  have hc := (thetaElement_commutes_integral (permutationIntegral exponentSwap)).eq
  have hp : enlargedIntegralHom (permutationIntegral exponentSwap) *
      enlargedIntegralHom (permutationIntegral exponentSwap) = 1 := by
    rw [← map_mul, ← map_mul, exponentSwap_square, map_one, map_one]
  change (thetaElement*_)*(thetaElement*_) = 1
  calc
    _ = (thetaElement*thetaElement) *
      (enlargedIntegralHom (permutationIntegral exponentSwap)*
        enlargedIntegralHom (permutationIntegral exponentSwap)) := by
      rw [mul_assoc, ← mul_assoc (enlargedIntegralHom _) thetaElement, ← hc]
      group
    _ = 1 := by rw [thetaElement_square,hp,mul_one]

/-- The common base reflection belongs to the required subgroup. -/
theorem qBase_mem : qBase ∈ enlargedH :=
  enlargedH.mul_mem thetaElement_mem (enlargedPermutation_mem exponentSwap)

/-- The common enlarged reflection squares to one. -/
theorem qGamma_square : qGamma*qGamma = 1 := by rw [qGamma, ← map_mul, qBase_square, map_one]

/-- The inclusion of the three-root subgroup into elementary Laurent matrices. -/
def threeRootInEL : threeRootSubgroup →* LaurentEL where
  toFun g := ⟨g.val, polynomialSubgroup_le (threeRoot_le_polynomial g.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of the three-root subgroup into the enlarged base group. -/
def threeRootInBase : threeRootSubgroup →* EnlargedBaseGroup := enlargedELHom.comp threeRootInEL

/-- The inclusion of the three-root subgroup into the enlarged group. -/
def threeRootInGamma : threeRootSubgroup →* EnlargedGamma := enlargedBase.comp threeRootInBase

/-- The axis transposition fixes every element of the three-root subgroup. -/
theorem exponentSwap_fixes_threeRoot (g : threeRootSubgroup) :
    matrixAction (permutationIntegral exponentSwap) g.val = g.val := by
  have h : ∀ t ∈ threeRootSubgroup, matrixAction (permutationIntegral exponentSwap) t = t := by
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem t ht =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact permutation_x _
      · exact permutation_y _
      · rw [permutation_z, exponentSwap_zero]
    | one => exact map_one _
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv,hx]
  exact h g.val g.property

/-- Integral conjugation implements the elementary action in the enlarged base group. -/
theorem integral_conjugate_enlarged (A : IntegralGroup) (g : LaurentEL) :
    enlargedIntegralHom A * enlargedELHom g * (enlargedIntegralHom A)⁻¹ =
      enlargedELHom (elementaryAction A g) := by
  change linearInEnlarged (SemidirectProduct.inr A) * linearInEnlarged (SemidirectProduct.inl g) *
    (linearInEnlarged (SemidirectProduct.inr A))⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg linearInEnlarged
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut (φ := elementaryActionHom) A g).symm

/-- Conjugation by the common reflection implements the intended base-group involution. -/
theorem qBase_conjugate (g : threeRootSubgroup) :
    qBase * threeRootInBase g * qBase⁻¹ = threeRootInBase (firstTransposition g) := by
  let P := enlargedIntegralHom (permutationIntegral exponentSwap)
  have hp : P * threeRootInBase g * P⁻¹ = threeRootInBase g := by
    rw [threeRootInBase, MonoidHom.comp_apply]
    rw [integral_conjugate_enlarged]
    exact congrArg enlargedELHom (Subtype.ext (exponentSwap_fixes_threeRoot g))
  calc
    _ = thetaElement * (P*threeRootInBase g*P⁻¹) * thetaElement⁻¹ := by
      dsimp only [qBase,P]
      group
    _ = thetaElement * threeRootInBase g * thetaElement⁻¹ := by rw [hp]
    _ = threeRootInBase (firstTransposition g) := by
      exact thetaElement_conjugate (SemidirectProduct.inl (threeRootInEL g))

/-- Conjugation by `qGamma` implements the common reflection on the three roots. -/
theorem qGamma_conjugate (g : threeRootSubgroup) :
    qGamma * threeRootInGamma g * qGamma⁻¹ = threeRootInGamma (firstTransposition g) := by
  change enlargedBase qBase * enlargedBase (threeRootInBase g) * (enlargedBase qBase)⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul, qBase_conjugate]
  rfl

end PolyCounterexample.GroupModel
