module

public import PolyCounterexample.Proof.Algebra.ThetaElementary
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The inverse Laurent variable associated with an axis. -/
def xiInverse (i : Axis) : Laurent := coefficient (some (i,false))

/-- Each Laurent variable times its inverse equals one. -/
theorem xi_mul_inverse (i : Axis) : xi i * xiInverse i = 1 := by
  change monomial (signedExponent i true) * monomial (signedExponent i false) = 1
  rw [← monomial_add]
  have he : signedExponent i true + signedExponent i false = 0 := by
    ext j
    by_cases h : i = j <;> simp [signedExponent, h]
  rw [he, monomial_zero]

/-- Each inverse Laurent variable times its variable equals one. -/
theorem xi_inverse_mul (i : Axis) : xiInverse i * xi i = 1 := by rw [mul_comm, xi_mul_inverse]

/-- The concrete Pswap matrix from page 8, with its Laurent inverse supplied. -/
def swapP : LaurentGL where
  val := !![1,0,0; 0,0,-xi 0; 0,-xi 0,0]
  inv := !![1,0,0; 0,0,-xiInverse 0; 0,-xiInverse 0,0]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, xi_mul_inverse]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, xi_inverse_mul]

/-- The multiplicative automorphism induced by the signed swap matrix. -/
def swapReflection : MulAut LaurentGL :=
  (inverseTranspose Laurent).trans (MulAut.conj swapP)

/-- Computes the signed-swap reflection on a Laurent matrix. -/
theorem swapReflection_apply (g : LaurentGL) :
    swapReflection g = swapP * inverseTranspose Laurent g * swapP⁻¹ := rfl

/-- Inverse transpose sends the signed swap matrix to its inverse. -/
theorem inverseTranspose_swapP : inverseTranspose Laurent swapP = swapP⁻¹ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The signed-swap reflection is involutive. -/
theorem swapReflection_involutive (g : LaurentGL) : swapReflection (swapReflection g) = g := by
  rw [swapReflection_apply, swapReflection_apply, map_mul, map_mul, map_inv,
    inverseTranspose_swapP, inverseTranspose_involutive, inv_inv]
  group

/-- Computes signed-swap reflection on the first principal root. -/
theorem swapReflection_x : swapReflection xMatrix = zMatrix 0 := by
  rw [swapReflection_apply, xMatrix, inverseTranspose_elem]
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapP, zMatrix, elem, Matrix.transvection, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, root12, root31, reverse, source, target,
      xi_mul_inverse, xi_inverse_mul]

/-- Computes signed-swap reflection on the second principal root. -/
theorem swapReflection_y : swapReflection yMatrix = yMatrix⁻¹ := by
  rw [swapReflection_apply, yMatrix, inverseTranspose_elem, elem_inv]
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapP, elem, Matrix.transvection, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, root23, reverse, source, target,
      xi_mul_inverse, xi_inverse_mul]

/-- Computes signed-swap reflection on the axis roots. -/
theorem swapReflection_z : swapReflection (zMatrix 0) = xMatrix := by
  rw [← swapReflection_x, swapReflection_involutive]

/-- The reflection fixes the first principal root matrix. -/
theorem theta_x : theta Laurent xMatrix = yMatrix := by
  rw [xMatrix, theta_elem]
  rfl

/-- The reflection action on the second principal root matrix. -/
theorem theta_y : theta Laurent yMatrix = xMatrix := by
  rw [← theta_x, theta_involutive]

/-- The reflection action on the axis-indexed root matrices. -/
theorem theta_z (i : Axis) : theta Laurent (zMatrix i) = (zMatrix i)⁻¹ := by
  rw [zMatrix, theta_elem, elem_inv]
  rfl

end PolyCounterexample.GroupModel
