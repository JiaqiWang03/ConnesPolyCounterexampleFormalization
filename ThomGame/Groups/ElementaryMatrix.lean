module

public import ThomGame.Groups.CompressorPresentation
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.Tactic.Abel

/-! Elementary matrices for the actual six roots of the compressor. -/

@[expose] public section
namespace ThomGame.ElementaryMatrix

open Compressor
variable {R : Type*} [CommRing R]

/-- The elementary unitriangular matrix associated with a root and coefficient. -/
def elem (r : Root) (c : R) : Matrix.GeneralLinearGroup Axis R :=
  Matrix.GeneralLinearGroup.transvection (source r) (target r) r.property c

/-- The underlying matrix of an elementary generator is the identity plus one off-diagonal entry. -/
theorem coe_elem (r : Root) (c : R) :
    (elem r c : Matrix Axis Axis R) = 1 + Matrix.single (source r) (target r) c := rfl

/-- The inverse of an elementary generator negates its coefficient. -/
theorem elem_inv (r : Root) (c : R) : (elem r c)⁻¹ = elem r (-c) := by
  apply Units.ext
  rfl

/-- An elementary generator with zero coefficient is the identity. -/
theorem elem_zero (r : Root) : elem r (0 : R) = 1 := by
  apply Units.ext
  simp [coe_elem]

/-- Elementary generators at the same root add their coefficients under multiplication. -/
theorem elem_add (r : Root) (a b : R) : elem r (a + b) = elem r a * elem r b := by
  apply Units.ext
  exact (Matrix.transvection_mul_transvection_same (i := source r) (j := target r) r.property a b).symm

/-- A natural power of an elementary generator multiplies its coefficient by the exponent. -/
theorem elem_pow (r : Root) (a : R) (n : Nat) : (elem r a) ^ n = elem r (n • a) := by
  induction n with
  | zero => simp [elem_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, elem_add]

/-- Elementary generators at separated roots commute. -/
theorem elem_commute (r s : Root) (hrs : separated r s) (a b : R) :
    Commute (elem r a) (elem s b) := by
  apply Units.ext
  change (1 + Matrix.single (source r) (target r) a) *
      (1 + Matrix.single (source s) (target s) b) =
    (1 + Matrix.single (source s) (target s) b) *
      (1 + Matrix.single (source r) (target r) a)
  simp [mul_add, add_mul, hrs.1.symm, hrs.2.symm]
  abel

/-- The commutator formula for three linked matrix transvections. -/
theorem chain_commutator {i j k : Axis} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : R) :
    Matrix.GeneralLinearGroup.transvection i j hij a *
      Matrix.GeneralLinearGroup.transvection j k hjk b *
      (Matrix.GeneralLinearGroup.transvection i j hij a)⁻¹ *
      (Matrix.GeneralLinearGroup.transvection j k hjk b)⁻¹ =
        Matrix.GeneralLinearGroup.transvection i k hik (a * b) := by
  apply Units.ext
  change ((1 + Matrix.single i j a) * (1 + Matrix.single j k b)) *
      (1 + Matrix.single i j (-a)) * (1 + Matrix.single j k (-b)) =
    1 + Matrix.single i k (a * b)
  simp [mul_add, add_mul, hij.symm, hjk.symm, hik.symm, ← Matrix.single_neg]
  abel

/-- The elementary-generator commutator relation across adjacent roots. -/
theorem elem_commutator (r : Root) (a b : R) :
    elem r a * elem (right r) b * (elem r a)⁻¹ * (elem (right r) b)⁻¹ =
      elem (across r) (a * b) :=
  chain_commutator r.property (third_ne_target r).symm (third_ne_source r).symm a b

/-- The alternate elementary commutator relation recovering the original root. -/
theorem elem_commutator_across (r : Root) (a b : R) :
    elem (across r) a * elem (reverse (right r)) b *
      (elem (across r) a)⁻¹ * (elem (reverse (right r)) b)⁻¹ = elem r (a * b) :=
  chain_commutator (third_ne_source r).symm (third_ne_target r) r.property a b

/-- Ring homomorphisms commute with the elementary-generator construction. -/
theorem map_elem {S : Type*} [CommRing S] (f : R →+* S) (r : Root) (c : R) :
    Matrix.GeneralLinearGroup.map f (elem r c) = elem r (f c) := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.map, coe_elem, Matrix.map_add, Matrix.map_one,
    Matrix.map_single]

end ThomGame.ElementaryMatrix
