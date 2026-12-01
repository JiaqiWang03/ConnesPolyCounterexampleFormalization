module

public import PolyCounterexample.Proof.TwoVariable.Interpolation
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

private def rowPermutation : Equiv.Perm (Fin 8) := Equiv.swap 2 3*Equiv.swap 5 6

private def lowerFactor : Matrix (Fin 8) (Fin 8) ℚ :=
  ![![1,0,0,0,0,0,0,0],![1,1,0,0,0,0,0,0],![1,3,1,0,0,0,0,0],![1,0,0,1,0,0,0,0],
    ![1,1,0,1,1,0,0,0],![1,3,1,1,3,1,0,0],![1,0,0,3,0,0,1,0],![1,1,0,3,3,0,1,1]]

private def upperFactor : Matrix (Fin 8) (Fin 8) ℚ :=
  ![![1,1,1,1,1,1,1,1],![0,1,2,0,1,2,0,1],![0,0,2,0,0,2,0,0],![0,0,0,1,1,1,2,2],
    ![0,0,0,0,1,2,0,2],![0,0,0,0,0,2,0,0],![0,0,0,0,0,0,2,2],![0,0,0,0,0,0,0,2]]

private theorem interpolation_lu :
    interpolationMatrix.submatrix rowPermutation id = lowerFactor*upperFactor := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [interpolationMatrix,rowPermutation,lowerFactor,upperFactor,exponents,leaves,
      Fin.sum_univ_succ,Equiv.Perm.mul_apply,Equiv.swap_apply_def]

/-- A small exact triangular certificate proves the determinant, avoiding
an expansion over all 8! permutations. -/
theorem interpolation_determinant : interpolationMatrix.det = 16 := by
  have hl : lowerFactor.IsLowerTriangular := by decide +kernel
  have hu : upperFactor.IsUpperTriangular := by decide +kernel
  have hd : (lowerFactor*upperFactor).det = 16 := by
    rw [Matrix.det_mul,Matrix.det_of_isLowerTriangular lowerFactor hl,Matrix.det_of_isUpperTriangular hu]
    norm_num [lowerFactor,upperFactor,Fin.prod_univ_succ]
  have hp := Matrix.det_permute rowPermutation interpolationMatrix
  have hs : Equiv.Perm.sign rowPermutation = 1 := by
    norm_num [rowPermutation,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap]
  rw [hs] at hp
  simp only [Units.val_one,Int.cast_one,one_mul] at hp
  rw [interpolation_lu] at hp
  exact hp.symm.trans hd

/-- The maximal absolute row sum of the interpolation inverse is attained with value 30. -/
theorem interpolation_inverse_row_max : (∑ j, |interpolationInverse 1 j|) = 30 := by
  norm_num [interpolationInverse,Fin.sum_univ_succ]

/-- The designated absolute column sum of the interpolation inverse is 33. -/
theorem interpolation_inverse_column_max : (∑ i, |interpolationInverse i 0|) = 33 := by
  norm_num [interpolationInverse,Fin.sum_univ_succ]

end PolyCounterexample.TwoVariable
