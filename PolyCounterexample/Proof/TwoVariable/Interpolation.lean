module

public import PolyCounterexample.Spec.TwoVariable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- The exact inverse of the eight-leaf interpolation matrix. -/
def interpolationInverse : Matrix (Fin 8) (Fin 8) ℚ :=
  ![![8,-6,-6,1,4,1,(-1/2:ℚ),(-1/2:ℚ)],
    ![-7,9,(9/2:ℚ),-2,(-11/2:ℚ),(-1/2:ℚ),1,(1/2:ℚ)],
    ![2,-3,-1,1,(3/2:ℚ),0,(-1/2:ℚ),0],
    ![-7,(9/2:ℚ),9,(-1/2:ℚ),(-11/2:ℚ),-2,(1/2:ℚ),1],
    ![5,-6,-6,1,7,1,-1,-1],
    ![-1,(3/2:ℚ),1,(-1/2:ℚ),(-3/2:ℚ),0,(1/2:ℚ),0],
    ![2,-1,-3,0,(3/2:ℚ),1,0,(-1/2:ℚ)],
    ![-1,1,(3/2:ℚ),0,(-3/2:ℚ),(-1/2:ℚ),0,(1/2:ℚ)]]

/-- The interpolation matrix is a left inverse of its certified inverse. -/
theorem interpolation_inverse_right : interpolationMatrix*interpolationInverse = 1 := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [interpolationMatrix,interpolationInverse,exponents,leaves,Fin.sum_univ_succ]

/-- The interpolation matrix is a right inverse of its certified inverse. -/
theorem interpolation_inverse_left : interpolationInverse*interpolationMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [interpolationMatrix,interpolationInverse,exponents,leaves,Fin.sum_univ_succ]

/-- Bounds each row sum of absolute entries of the interpolation inverse. -/
theorem interpolation_inverse_row_bound (i : Fin 8) :
    (∑ j, |interpolationInverse i j|) ≤ 30 := by
  fin_cases i <;> norm_num [interpolationInverse,Fin.sum_univ_succ]

/-- Bounds each column sum of absolute entries of the interpolation inverse. -/
theorem interpolation_inverse_column_bound (j : Fin 8) :
    (∑ i, |interpolationInverse i j|) ≤ 33 := by
  fin_cases j <;> norm_num [interpolationInverse,Fin.sum_univ_succ]

end PolyCounterexample.TwoVariable
