module

public import PolyCounterexample.Spec.GroupBase
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix
variable (R : Type*) [CommRing R]

/-- The inverse-transpose matrix associated with a general linear element. -/
def inverseTransposeMatrix (g : Matrix.GeneralLinearGroup Axis R) :
    Matrix.GeneralLinearGroup Axis R where
  val := g.inv.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]

/-- The inverse-transpose automorphism on invertible matrices. -/
def inverseTranspose : MulAut (Matrix.GeneralLinearGroup Axis R) where
  toFun := inverseTransposeMatrix R
  invFun := inverseTransposeMatrix R
  left_inv g := Units.ext rfl
  right_inv g := Units.ext rfl
  map_mul' g h := by
    apply Units.ext
    change (h.inv*g.inv).transpose = g.inv.transpose*h.inv.transpose
    exact Matrix.transpose_mul h.inv g.inv

/-- Inverse transpose is involutive. -/
theorem inverseTranspose_involutive (g : Matrix.GeneralLinearGroup Axis R) :
    inverseTranspose R (inverseTranspose R g) = g := Units.ext rfl

/-- Computes inverse transpose on an elementary matrix. -/
theorem inverseTranspose_elem (r : Root) (c : R) :
    inverseTranspose R (elem r c) = elem (reverse r) (-c) := by
  apply Units.ext
  change (1+Matrix.single (source r) (target r) (-c)).transpose =
    1+Matrix.single (target r) (source r) (-c)
  simp

/-- The constant matrix Dsign J₀ from (2.11). -/
def signJ : Matrix.GeneralLinearGroup Axis R where
  val := !![0,0,1; 0,-1,0; 1,0,0]
  inv := !![0,0,1; 0,-1,0; 1,0,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The signed permutation matrix squares to one. -/
theorem signJ_square : signJ R*signJ R = 1 := (signJ R).val_inv |> Units.ext

/-- The signed permutation matrix is its own inverse. -/
theorem signJ_inv : (signJ R)⁻¹ = signJ R := Units.ext rfl

/-- Inverse transpose fixes the signed permutation matrix. -/
theorem inverseTranspose_signJ : inverseTranspose R (signJ R) = signJ R := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- ϑ(X) = Dsign J₀ (X⁻¹)ᵀ J₀ Dsign. -/
def theta : MulAut (Matrix.GeneralLinearGroup Axis R) :=
  (inverseTranspose R).trans (MulAut.conj (signJ R))

/-- Computes the action of `theta` on a general linear matrix. -/
theorem theta_apply (g : Matrix.GeneralLinearGroup Axis R) :
    theta R g = signJ R * inverseTranspose R g * (signJ R)⁻¹ := rfl

/-- The twisted inverse-transpose automorphism is involutive. -/
theorem theta_involutive (g : Matrix.GeneralLinearGroup Axis R) : theta R (theta R g) = g := by
  rw [theta_apply, theta_apply, map_mul, map_mul, map_inv, inverseTranspose_signJ,
    inverseTranspose_involutive, signJ_inv]
  calc
    _ = (signJ R*signJ R) * g * (signJ R*signJ R) := by group
    _ = g := by rw [signJ_square]; simp

end PolyCounterexample.GroupModel
