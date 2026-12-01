module

public import PolyCounterexample.Proof.TwoVariable.WitnessSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Scaling the second witness by `2^16` recovers its unscaled version. -/
theorem witnessY_scale (ds : Symbol → A) : (2^16:ℚ) • witnessY ds = witnessYUnscaled ds := by
  rw [witnessY,smul_smul]
  norm_num

/-- The witness root path evaluates to the corresponding one-sided readout. -/
theorem witness_pathOne (ds : Symbol → A) (a : ℕ) :
    evalPair witnessX (witnessY ds) (pathOne a) = witnessYUnscaled ds*((4:ℚ) • witnessX)^a := by
  simp only [pathOne,map_mul,map_smul,map_pow,pairEval_X,pairEval_Y,witnessY_scale]

/-- The witness leaf path evaluates to the corresponding two-sided readout. -/
theorem witness_pathTwo (ds : Symbol → A) (a b : ℕ) :
    evalPair witnessX (witnessY ds) (pathTwo a b) =
      (witnessYUnscaled ds*((4:ℚ) • witnessX)^a*witnessYUnscaled ds-
        ((1:ℚ)^a+2^a+3^a) • (1:Matrix (Fin 12) (Fin 12) A))*((4:ℚ) • witnessX)^b := by
  simp only [pathTwo,map_mul,map_smul,map_pow,pairEval_X,pairEval_Y,map_sub,map_one,witness_pathOne]
  rw [← mul_smul_comm,witnessY_scale]

/-- Computes powers of the scaled root value in the witness. -/
theorem witness_scaled_power (a : ℕ) :
    ((4:ℚ) • (witnessX:Matrix (Fin 12) (Fin 12) A))^a =
      Matrix.diagonal (fun i => algebraMap ℚ A ((4*blockEigenvalue i)^a)) := by
  rw [witnessX,← Matrix.diagonal_smul,Matrix.diagonal_pow]
  apply congrArg Matrix.diagonal
  funext i
  change ((4:ℚ) • (algebraMap ℚ A (blockEigenvalue i)))^a = _
  simp only [Algebra.smul_def,← map_mul,← map_pow]

/-- Computes the root row of the second witness. -/
theorem witnessY_root_row (ds : Symbol → A) (j : Fin 12) :
    witnessYUnscaled ds 0 j = if 1 ≤ j.val ∧ j.val ≤ 3 then 1 else 0 := by
  fin_cases j <;> norm_num [witnessYUnscaled,treeAdjacency,leafParent]

/-- Computes a nonleaf vertex row of the second witness. -/
theorem witnessY_vertex_row (ds : Symbol → A) (u : Fin 3) (j : Fin 12) :
    witnessYUnscaled ds ⟨u.val+1,by omega⟩ j =
      if j.val = 0 then 1 else if hj : 4 ≤ j.val then
        if leafParent ⟨j.val-4,by omega⟩ = u then 1 else 0 else 0 := by
  fin_cases u <;> fin_cases j <;> norm_num [witnessYUnscaled,treeAdjacency,leafParent]

/-- Computes the leaf-block entries of the second witness. -/
theorem witnessY_leaf_entry (ds : Symbol → A) (i j : Fin 8) :
    witnessYUnscaled ds ⟨i.val+4,by omega⟩ ⟨j.val+4,by omega⟩ = witnessLeafBlock ds i j := by
  have hi : ¬(i.val+4 = 0) := by omega
  have hj : ¬(j.val+4 = 0) := by omega
  have hip : ¬ j.val+4 = (leafParent i).val+1 := by have := (leafParent i).isLt; omega
  simp [witnessYUnscaled,treeAdjacency,hi,hj,hip]

end PolyCounterexample.TwoVariable
