module

public import PolyCounterexample.Proof.Algebra.RootConjugation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The root of type `(2, 1)` in the enlarged construction. -/
def root32 : Root := ⟨(2,1), by decide⟩

/-- The root of type `(1, 0)` in the enlarged construction. -/
def root21 : Root := ⟨(1,0), by decide⟩

/-- The root of type `(0, 2)` in the enlarged construction. -/
def root13 : Root := ⟨(0,2), by decide⟩

/-- An elementary Laurent matrix bundled with its subgroup membership proof. -/
def elementaryEL (r : Root) (c : Laurent) : LaurentEL := ⟨elem r c,elem_mem_elementary r c⟩

/-- An elementary Laurent matrix viewed in the enlarged group. -/
def elementaryGamma (r : Root) (c : Laurent) : EnlargedGamma := rootInGamma (elementaryEL r c)

/-- Inversion of an enlarged elementary element negates its Laurent coefficient. -/
theorem elementaryGamma_inv (r : Root) (c : Laurent) :
    (elementaryGamma r c)⁻¹ = elementaryGamma r (-c) := by
  rw [elementaryGamma, ← map_inv]
  exact congrArg rootInGamma (Subtype.ext (elem_inv r c))

/-- Elementary elements at separated roots commute in the enlarged group. -/
theorem elementaryGamma_commute (r s : Root) (hrs : separated r s) (a b : Laurent) :
    Commute (elementaryGamma r a) (elementaryGamma s b) := by
  apply Commute.map
  exact Subtype.ext (elem_commute r s hrs a b).eq

/-- Integral conjugation acts on enlarged elementary elements by the matrix action. -/
theorem integral_conjugate_elementary (A : IntegralGroup) (r : Root) (c : Laurent) :
    integralInGamma A*elementaryGamma r c*(integralInGamma A)⁻¹ =
      elementaryGamma r (ringAction A c) := by
  rw [elementaryGamma,integral_conjugate_root]
  exact congrArg rootInGamma (Subtype.ext (map_elem (ringAction A).toRingHom r c))

/-- Reflection conjugation acts on enlarged elementary elements by `theta`. -/
theorem thetaGamma_conjugate_elementary (r : Root) (c : Laurent) :
    enlargedBase thetaElement*elementaryGamma r c*(enlargedBase thetaElement)⁻¹ =
      elementaryGamma (reflectedRoot r) (reflectedCoefficient r c) := by
  change enlargedBase thetaElement*enlargedBase (linearInEnlarged (SemidirectProduct.inl (elementaryEL r c)))*
    (enlargedBase thetaElement)⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul,thetaElement_conjugate]
  apply congrArg rootInGamma
  exact Subtype.ext (theta_elem r c)

/-- The first principal enlarged root is an elementary element. -/
theorem xGamma_elementary : xGamma = elementaryGamma root12 1 := rfl

/-- Each enlarged axis root is an elementary element. -/
theorem zGamma_elementary (i : Axis) : zGamma i = elementaryGamma root31 (xi i) := rfl

/-- The distinguished commutator of the principal shear and first root. -/
def commutatorGamma : EnlargedGamma := xGamma*zGamma 0*xGamma⁻¹*(zGamma 0)⁻¹

/-- The distinguished commutator is an elementary element at the product root. -/
theorem commutatorGamma_elementary : commutatorGamma = elementaryGamma root32 (-xi 0) := by
  change rootInGamma xInEL * rootInGamma (zInEL 0) * (rootInGamma xInEL)⁻¹ *
    (rootInGamma (zInEL 0))⁻¹ = rootInGamma _
  rw [← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
  apply congrArg rootInGamma
  apply Subtype.ext
  change elem root12 1*elem root31 (xi 0)*(elem root12 1)⁻¹*(elem root31 (xi 0))⁻¹ = elem root32 (-xi 0)
  rw [elem_inv,elem_inv]
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_elem,root12,root31,root32,source,target,Matrix.mul_apply,Fin.sum_univ_three]

/-- Distinct enlarged axis roots commute. -/
theorem zGamma_commute (i j : Axis) : Commute (zGamma i) (zGamma j) :=
  elementaryGamma_commute root31 root31 (by decide) (xi i) (xi j)

/-- The distinguished commutator commutes with the first principal root. -/
theorem commutatorGamma_commutes_x : Commute commutatorGamma xGamma := by
  rw [commutatorGamma_elementary,xGamma_elementary]
  exact elementaryGamma_commute root32 root12 (by decide) _ _

/-- The distinguished commutator commutes with the axis root. -/
theorem commutatorGamma_commutes_z (i : Axis) : Commute commutatorGamma (zGamma i) := by
  rw [commutatorGamma_elementary,zGamma_elementary]
  exact elementaryGamma_commute root32 root31 (by decide) _ _

/-- The enlarged reflection commutes with the axis root. -/
theorem vGamma_commutes_z (i : Axis) : Commute enlargedV (zGamma i) :=
  enlargedV_commutes (enlargedZ_mem i)

end PolyCounterexample.GroupModel
