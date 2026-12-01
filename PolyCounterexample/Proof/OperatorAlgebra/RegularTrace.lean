module

public import PolyCounterexample.Proof.OperatorAlgebra.RegularRepresentation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]
local instance : DecidableEq G := Classical.decEq G

/-- The adjoint of a left translation is translation by the inverse. -/
theorem leftRegular_star (g : G) : star (leftRegular g) = leftRegular g⁻¹ := by
  change star ((hilbertPermutation (Equiv.mulLeft g) : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert G) :
    GroupHilbert G →L[ℂ] GroupHilbert G) = _
  rw [LinearIsometryEquiv.star_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext h
  change f (g*h) = f ((g⁻¹)⁻¹*h)
  rw [inv_inv]

/-- Every left translation is a unitary operator. -/
theorem leftRegular_unitary (g : G) :
    star (leftRegular g)*leftRegular g = 1 ∧ leftRegular g*star (leftRegular g) = 1 := by
  rw [leftRegular_star,← leftRegular_mul,← leftRegular_mul,inv_mul_cancel,mul_inv_cancel,leftRegular_one]
  exact ⟨rfl,rfl⟩

/-- Every left translation has operator norm at most one. -/
theorem leftRegular_norm_le_one (g : G) : ‖leftRegular g‖ ≤ 1 := by
  apply (leftRegular g).opNorm_le_bound (by norm_num)
  intro f
  rw [leftRegular_norm_map,one_mul]

/-- The faithful regular representation of the complex group algebra. -/
def regularAlgebra : GroupAlgebra G →ₐ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  MonoidAlgebra.lift ℂ _ G leftRegularHom

/-- The regular representation sends a basis monomial to a scalar multiple of left translation. -/
@[simp] theorem regularAlgebra_single (g : G) (c : ℂ) :
    regularAlgebra (MonoidAlgebra.single g c) = c • leftRegular g :=
  MonoidAlgebra.lift_single _ _ _

/-- A group unit in the group algebra maps to the corresponding left translation. -/
@[simp] theorem regularAlgebra_unit (g : G) : regularAlgebra (groupUnit g) = leftRegular g := by
  change regularAlgebra (MonoidAlgebra.single g 1) = _
  rw [regularAlgebra_single,one_smul]

/-- The regular representation respects the canonical involution on the group algebra. -/
theorem regularAlgebra_star (p : GroupAlgebra G) : regularAlgebra (star p) = star (regularAlgebra p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    rw [star_zero,map_zero]
    exact (star_zero (GroupHilbert G →L[ℂ] GroupHilbert G)).symm
  | add p q hp hq =>
    rw [star_add,map_add,hp,hq,map_add]
    exact (star_add (regularAlgebra p) (regularAlgebra q)).symm
  | single g c =>
    change regularAlgebra (groupAdjoint (MonoidAlgebra.single g c)) = _
    rw [groupAdjoint_single,regularAlgebra_single,regularAlgebra_single,star_smul,leftRegular_star]

/-- The vector state at the identity, on the actual Hilbert-space operators. -/
def regularTrace : (GroupHilbert G →L[ℂ] GroupHilbert G) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ (delta (1 : G)) (T (delta 1))
  map_add' S T := by simp
  map_smul' c T := by simp

/-- The canonical trace is evaluation of the identity coefficient of the image of `delta 1`. -/
@[simp] theorem regularTrace_apply (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    regularTrace T = T (delta 1) 1 := by
  change inner ℂ (lp.single 2 1 1) (T (delta 1)) = _
  rw [lp.inner_single_left]
  simp

/-- The operator-valued regular trace restricts to the group-algebra trace. -/
theorem regularTrace_algebra (p : GroupAlgebra G) : regularTrace (regularAlgebra p) = groupTrace p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,groupTrace_add,hp,hq]
  | single g c =>
    rw [regularAlgebra_single,map_smul,regularTrace_apply,leftRegular_delta,mul_one,delta_apply,groupTrace_single]
    split_ifs <;> simp

/-- Applying a represented group-algebra element to `delta 1` recovers its coefficients. -/
theorem regularAlgebra_delta (p : GroupAlgebra G) (g : G) : regularAlgebra p (delta 1) g = p.coeff g := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single h c =>
    rw [regularAlgebra_single]
    change c*(leftRegular h (delta 1) g) = _
    rw [leftRegular_delta,mul_one,delta_apply]
    simp [MonoidAlgebra.coeff_single,Finsupp.single_apply]

/-- The regular representation of the group algebra is injective. -/
theorem regularAlgebra_injective : Function.Injective (regularAlgebra (G := G)) := by
  intro p q h
  ext g
  rw [← regularAlgebra_delta,← regularAlgebra_delta,h]

/-- The canonical trace is positive on positive operators of the form `star T * T`. -/
theorem regularTrace_positive (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    0 ≤ (regularTrace (star T*T)).re := by
  change 0 ≤ (inner ℂ (delta 1) ((star T) (T (delta 1)))).re
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := T (delta 1))

/-- Evaluation in the group algebra agrees with evaluation in the regular representation. -/
theorem regular_eval (S : Fin 6 → G) (p : NCPolynomial ℤ) :
    regularAlgebra (eval (fun j => groupUnit (S j)) p) = eval (fun j => leftRegular (S j)) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single w c =>
    change regularAlgebra (eval (fun j => groupUnit (S j)) (monomial w c)) =
      eval (fun j => leftRegular (S j)) (monomial w c)
    rw [eval_monomial,eval_monomial,map_zsmul,word_groupUnit,regularAlgebra_unit]
    congr 1
    exact FreeMonoid.hom_map_lift leftRegularHom S w

end PolyCounterexample.GroupModel
