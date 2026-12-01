module

public import PolyCounterexample.Spec.GroupAlgebra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

local instance : DecidableEq G := Classical.decEq G

/-- Coefficients of the group adjoint are conjugated coefficients at the inverse group element. -/
@[simp] theorem groupAdjoint_coeff (p : GroupAlgebra G) (g : G) :
    (groupAdjoint p).coeff g = star (p.coeff g⁻¹) := rfl

/-- The group adjoint preserves zero. -/
@[simp] theorem groupAdjoint_zero : groupAdjoint (0 : GroupAlgebra G) = 0 := by
  ext; simp

/-- The group adjoint preserves addition. -/
@[simp] theorem groupAdjoint_add (p q : GroupAlgebra G) :
    groupAdjoint (p+q) = groupAdjoint p + groupAdjoint q := by
  ext; simp

/-- The adjoint of a group-algebra monomial inverts its group element and stars its coefficient. -/
@[simp] theorem groupAdjoint_single (g : G) (c : ℂ) :
    groupAdjoint (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) := by
  ext h
  change star ((Finsupp.single g c) h⁻¹) = (Finsupp.single g⁻¹ (star c)) h
  simp only [Finsupp.single_apply, apply_ite star, star_zero]
  congr 1
  exact propext ⟨fun he => by simpa using congrArg Inv.inv he,
    fun he => by simpa using congrArg Inv.inv he⟩

/-- The group adjoint is involutive. -/
theorem groupAdjoint_involutive (p : GroupAlgebra G) : groupAdjoint (groupAdjoint p) = p := by
  ext; simp

/-- The group adjoint reverses multiplication. -/
theorem groupAdjoint_mul (p q : GroupAlgebra G) :
    groupAdjoint (p*q) = groupAdjoint q * groupAdjoint p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => simp [add_mul, hp, hr, mul_add]
  | single g c =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q r hq hr => simp [mul_add, hq, hr, add_mul]
    | single h d => simp [MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm]

instance groupAlgebraStar : Star (GroupAlgebra G) := ⟨groupAdjoint⟩

instance groupAlgebraStarRing : StarRing (GroupAlgebra G) where
  star_involutive := groupAdjoint_involutive
  star_mul := groupAdjoint_mul
  star_add := groupAdjoint_add

/-- The star of a group unit is the unit at the inverse group element. -/
@[simp] theorem star_groupUnit (g : G) : star (groupUnit g) = groupUnit g⁻¹ := by
  change groupAdjoint (MonoidAlgebra.single g 1) = MonoidAlgebra.single g⁻¹ 1
  simp

/-- A group unit of order dividing two is selfadjoint. -/
theorem groupUnit_selfadjoint {g : G} (hg : g*g = 1) : star (groupUnit g) = groupUnit g := by
  rw [star_groupUnit, (eq_inv_of_mul_eq_one_left hg).symm]

/-- The group trace of zero is zero. -/
@[simp] theorem groupTrace_zero : groupTrace (0 : GroupAlgebra G) = 0 := rfl

/-- The group trace is additive. -/
@[simp] theorem groupTrace_add (p q : GroupAlgebra G) : groupTrace (p+q) = groupTrace p + groupTrace q := rfl

/-- The group trace preserves subtraction. -/
@[simp] theorem groupTrace_sub (p q : GroupAlgebra G) : groupTrace (p-q) = groupTrace p - groupTrace q := rfl

/-- The group trace preserves negation. -/
@[simp] theorem groupTrace_neg (p : GroupAlgebra G) : groupTrace (-p) = -groupTrace p := rfl

/-- The group trace of a monomial selects its identity coefficient. -/
@[simp] theorem groupTrace_single (g : G) (c : ℂ) :
    groupTrace (MonoidAlgebra.single g c) = if g = 1 then c else 0 := by
  classical
  change (Finsupp.single g c) 1 = _
  split_ifs with h
  · subst g; exact Finsupp.single_eq_same
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

/-- The group trace of one is one. -/
@[simp] theorem groupTrace_one : groupTrace (1 : GroupAlgebra G) = 1 := by
  change groupTrace (MonoidAlgebra.single 1 1) = 1
  simp

/-- The group trace commutes with the star operation. -/
@[simp] theorem groupTrace_star (p : GroupAlgebra G) : groupTrace (star p) = star (groupTrace p) := by
  change (groupAdjoint p).coeff 1 = star (p.coeff 1)
  simp

/-- The group trace is invariant under swapping a product's factors. -/
theorem groupTrace_mul_comm (p q : GroupAlgebra G) : groupTrace (p*q) = groupTrace (q*p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => simp [add_mul, hp, hr, mul_add]
  | single g c =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q r hq hr => simp [mul_add, hq, hr, add_mul]
    | single h d =>
      simp only [MonoidAlgebra.single_mul_single, groupTrace_single]
      simp only [mul_eq_one_comm, mul_comm]

/-- The group trace of a star-product is nonnegative on the real part. -/
theorem groupTrace_star_mul (p : GroupAlgebra G) :
    groupTrace (star p*p) = ∑ g ∈ p.coeff.support, (Complex.normSq (p.coeff g) : ℂ) := by
  rw [groupTrace_mul_comm]
  unfold groupTrace
  rw [MonoidAlgebra.coeff_mul_apply_left]
  change p.coeff.sum (fun g c => c * (groupAdjoint p).coeff (g⁻¹*1)) = _
  simp [Finsupp.sum, Complex.mul_conj]

/-- The group trace is positive on Hermitian squares. -/
theorem groupTrace_positive (p : GroupAlgebra G) : 0 ≤ (groupTrace (star p*p)).re := by
  rw [groupTrace_star_mul]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- A group unit has trace one at the identity and zero otherwise. -/
@[simp] theorem groupTrace_groupUnit {g : G} (hg : g ≠ 1) : groupTrace (groupUnit g) = 0 := by
  change groupTrace (MonoidAlgebra.single g 1) = 0
  simp [hg]

end PolyCounterexample.GroupModel
