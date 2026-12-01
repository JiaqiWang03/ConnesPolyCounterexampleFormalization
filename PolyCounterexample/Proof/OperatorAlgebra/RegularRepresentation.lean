module

public import PolyCounterexample.Proof.Algebra.ComplexEvaluation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The square-summable complex functions on a group. -/
abbrev GroupHilbert (G : Type*) := lp (fun _ : G => ℂ) 2

/-- Reindexing the standard ℓ² basis is a surjective linear isometry. -/
def hilbertPermutation {G : Type*} (e : G ≃ G) : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert G where
  toFun f := ⟨fun g => f (e.symm g),
    memℓp_gen (e.symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
  invFun f := ⟨fun g => f (e g),
    memℓp_gen (e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
  left_inv f := by apply lp.ext; funext g; simp
  right_inv f := by apply lp.ext; funext g; simp
  map_add' f h := by apply lp.ext; rfl
  map_smul' c f := by apply lp.ext; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.symm.tsum_eq (fun g => ‖f g‖ ^ (2 : ENNReal).toReal)

variable {G : Type*} [Group G]
local instance : DecidableEq G := Classical.decEq G

/-- Left translation by a group element on the regular-representation Hilbert space. -/
def leftRegular (g : G) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  (hilbertPermutation (Equiv.mulLeft g)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Left translation acts by precomposition with left multiplication by the inverse. -/
@[simp] theorem leftRegular_apply (g : G) (f : GroupHilbert G) (h : G) :
    leftRegular g f h = f (g⁻¹*h) := rfl

/-- The identity group element acts as the identity operator. -/
theorem leftRegular_one : leftRegular (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext h
  simp

/-- Left translation turns group multiplication into operator composition. -/
theorem leftRegular_mul (g h : G) : leftRegular (g*h) = leftRegular g*leftRegular h := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext k
  change f ((g*h)⁻¹*k) = f (h⁻¹*(g⁻¹*k))
  simp [mul_assoc]

/-- The left regular representation as a monoid homomorphism into bounded operators. -/
def leftRegularHom : G →* (GroupHilbert G →L[ℂ] GroupHilbert G) where
  toFun := leftRegular
  map_one' := leftRegular_one
  map_mul' := leftRegular_mul

/-- Every left translation is an isometry. -/
theorem leftRegular_norm_map (g : G) (f : GroupHilbert G) : ‖leftRegular g f‖ = ‖f‖ :=
  (hilbertPermutation (Equiv.mulLeft g)).norm_map f

/-- The standard basis vector supported at a group element. -/
def delta (g : G) : GroupHilbert G := lp.single 2 g 1

/-- Evaluating a standard basis vector gives the corresponding Kronecker delta. -/
@[simp] theorem delta_apply (g h : G) : delta g h = if g = h then 1 else 0 := by
  classical
  simp [delta,lp.single_apply,Pi.single_apply,eq_comm]

/-- Every standard basis vector has norm one. -/
theorem delta_norm (g : G) : ‖delta g‖ = 1 := by
  rw [delta,lp.norm_single (by norm_num)]
  norm_num

/-- Left translation permutes the standard basis according to group multiplication. -/
theorem leftRegular_delta (g h : G) : leftRegular g (delta h) = delta (g*h) := by
  apply lp.ext
  funext k
  simp only [leftRegular_apply,delta_apply]
  congr 1
  exact propext (eq_inv_mul_iff_mul_eq)

end PolyCounterexample.GroupModel
