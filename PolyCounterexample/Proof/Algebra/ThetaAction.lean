module

public import PolyCounterexample.Proof.Algebra.ThetaElementary
public import PolyCounterexample.Proof.Algebra.ElementaryAction
public import PolyCounterexample.Proof.Algebra.CentralizerExtension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The reflection automorphism restricted to elementary Laurent matrices. -/
def thetaEL : MulAut LaurentEL where
  toFun g := ⟨theta Laurent g.val, theta_mem_elementary g.property⟩
  invFun g := ⟨theta Laurent g.val, theta_mem_elementary g.property⟩
  left_inv g := Subtype.ext (theta_involutive Laurent g.val)
  right_inv g := Subtype.ext (theta_involutive Laurent g.val)
  map_mul' g h := Subtype.ext ((theta Laurent).map_mul g.val h.val)

/-- The elementary Laurent reflection is involutive. -/
theorem thetaEL_square : thetaEL*thetaEL = 1 := by
  apply MulEquiv.ext
  intro g
  exact Subtype.ext (theta_involutive Laurent g.val)

/-- The elementary reflection is compatible with the integral action. -/
theorem thetaEL_commutes_action (A : IntegralGroup) (g : LaurentEL) :
    thetaEL (elementaryAction A g) = elementaryAction A (thetaEL g) := by
  apply Subtype.ext
  exact (theta_map (ringAction A).toRingHom g.val).symm

/-- The reflection automorphism on the linear extension. -/
def thetaLinear : MulAut LinearExtension where
  toFun g := ⟨thetaEL g.left,g.right⟩
  invFun g := ⟨thetaEL g.left,g.right⟩
  left_inv g := by
    apply SemidirectProduct.ext
    · exact Subtype.ext (theta_involutive Laurent g.left.val)
    · rfl
  right_inv g := by
    apply SemidirectProduct.ext
    · exact Subtype.ext (theta_involutive Laurent g.left.val)
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change thetaEL (g.left*elementaryAction g.right h.left) =
        thetaEL g.left*elementaryAction g.right (thetaEL h.left)
      rw [map_mul, thetaEL_commutes_action]
    · rfl

/-- The linear-extension reflection is involutive. -/
theorem thetaLinear_square : thetaLinear*thetaLinear = 1 := by
  apply MulEquiv.ext
  intro g
  apply SemidirectProduct.ext
  · exact Subtype.ext (theta_involutive Laurent g.left.val)
  · rfl

/-- A checked order-two action, used for adjoining the reflection ϑ. -/
def c2Action {K : Type*} [Group K] (a : K) (ha : a*a = 1) : C2 →* K where
  toFun c := if c = 1 then 1 else a
  map_one' := by simp
  map_mul' c d := by
    have classify : ∀ z : C2, z = 1 ∨ z = c2Generator := by decide
    rcases classify c with rfl | rfl <;> rcases classify d with rfl | rfl <;>
      simp [c2Generator_square, c2Generator_ne_one, ha]

/-- The order-two homomorphism sends its generator to the supplied involution. -/
theorem c2Action_generator {K : Type*} [Group K] (a : K) (ha : a*a = 1) :
    c2Action a ha c2Generator = a := by simp [c2Action, c2Generator_ne_one]

/-- The specified first enlarged base group G′ in (2.11). -/
abbrev EnlargedBaseGroup := LinearExtension ⋊[c2Action thetaLinear thetaLinear_square] C2

/-- The inclusion of the linear extension into the enlarged base group. -/
def linearInEnlarged : LinearExtension →* EnlargedBaseGroup := SemidirectProduct.inl

/-- The reflection generator in the enlarged base group. -/
def thetaElement : EnlargedBaseGroup := SemidirectProduct.inr c2Generator

/-- The reflection generator in the enlarged base group squares to one. -/
theorem thetaElement_square : thetaElement*thetaElement = 1 := by
  rw [thetaElement, ← map_mul, c2Generator_square, map_one]

/-- Conjugation by the reflection generator implements `thetaLinear`. -/
theorem thetaElement_conjugate (g : LinearExtension) :
    thetaElement * linearInEnlarged g * thetaElement⁻¹ = linearInEnlarged (thetaLinear g) := by
  change SemidirectProduct.inr c2Generator * SemidirectProduct.inl g *
    (SemidirectProduct.inr c2Generator)⁻¹ = _
  rw [← map_inv, ← SemidirectProduct.inl_aut, c2Action_generator]
  rfl

end PolyCounterexample.GroupModel
