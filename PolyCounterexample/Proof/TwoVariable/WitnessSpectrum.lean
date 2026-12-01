module

public import PolyCounterexample.Proof.TwoVariable.PairEvaluation
public import PolyCounterexample.Proof.TwoVariable.WitnessPayload
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- The rank-one corner projection at the root vertex. -/
def rootCorner : Matrix (Fin 12) (Fin 12) A :=
  Matrix.diagonal (fun i => if i = 0 then 1 else 0)

/-- The first witness is annihilated by the polynomial `chi`. -/
theorem witnessX_chi (B : Matrix (Fin 12) (Fin 12) A) : evalPair witnessX B chi = 0 := by
  have hy : evalPair (witnessX:Matrix (Fin 12) (Fin 12) A) B chi = evalPair witnessX 0 chi := by
    rw [pairEval_chi,pairEval_chi]
  rw [hy]
  conv_lhs => rw [witnessX,show (0:Matrix (Fin 12) (Fin 12) A) = Matrix.diagonal (0:Fin 12 → A) from Matrix.diagonal_zero.symm]
  rw [pairEval_diagonal (fun i => algebraMap ℚ A (blockEigenvalue i)) (0:Fin 12 → A) chi]
  have he : (fun i : Fin 12 => evalPair (algebraMap ℚ A (blockEigenvalue i)) 0 chi) = 0 := by
    funext i
    have hz : evalPair (blockEigenvalue i) (0:ℚ) chi = 0 := by
      fin_cases i <;> norm_num [pairEval_chi,blockEigenvalue]
    have hm := pairEval_map (Algebra.ofId ℚ A) (blockEigenvalue i) 0 chi
    rw [hz,map_zero] at hm
    exact hm.symm
  simp only [Pi.zero_apply]
  rw [he]
  exact Matrix.diagonal_zero

/-- Evaluating `corner` at the first witness gives the root corner projection. -/
theorem witnessX_corner (B : Matrix (Fin 12) (Fin 12) A) : evalPair witnessX B corner = rootCorner := by
  have hy : evalPair (witnessX:Matrix (Fin 12) (Fin 12) A) B corner = evalPair witnessX 0 corner := by
    rw [pairEval_corner,pairEval_corner]
  rw [hy]
  conv_lhs => rw [witnessX,show (0:Matrix (Fin 12) (Fin 12) A) = Matrix.diagonal (0:Fin 12 → A) from Matrix.diagonal_zero.symm]
  rw [pairEval_diagonal (fun i => algebraMap ℚ A (blockEigenvalue i)) (0:Fin 12 → A) corner]
  unfold rootCorner
  apply congrArg Matrix.diagonal
  funext i
  have hz : evalPair (blockEigenvalue i) (0:ℚ) corner = if i = 0 then 1 else 0 := by
    fin_cases i <;> norm_num [pairEval_corner,blockEigenvalue]
  have hm := pairEval_map (Algebra.ofId ℚ A) (blockEigenvalue i) 0 corner
  rw [hz] at hm
  simpa using hm.symm

/-- Left multiplication by the root corner selects the root row. -/
theorem rootCorner_left (M : Matrix (Fin 12) (Fin 12) A) (i j : Fin 12) :
    ((rootCorner (A := A))*M) i j = if i = 0 then M 0 j else 0 := by
  rw [rootCorner,Matrix.diagonal_mul]
  split_ifs with h
  · subst i
    exact one_mul _
  · exact zero_mul _

/-- Right multiplication by the root corner selects the root column. -/
theorem rootCorner_right (M : Matrix (Fin 12) (Fin 12) A) (i j : Fin 12) :
    (M*(rootCorner (A := A))) i j = if j = 0 then M i 0 else 0 := by
  rw [rootCorner,Matrix.mul_diagonal]
  split_ifs with h
  · subst j
    exact mul_one _
  · exact mul_zero _

/-- Conjugation by the root corner isolates the root entry. -/
theorem rootCorner_sandwich (M : Matrix (Fin 12) (Fin 12) A) :
    rootCorner*M*rootCorner = Matrix.single 0 0 (M 0 0) := by
  ext i j
  rw [rootCorner_right,rootCorner_left]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj,eq_comm,Matrix.single]

end PolyCounterexample.TwoVariable
