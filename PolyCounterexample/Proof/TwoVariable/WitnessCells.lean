module

public import PolyCounterexample.Proof.TwoVariable.WitnessRootPaths
public import PolyCounterexample.Proof.TwoVariable.WitnessSelfadjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Leaf-indexed entries of the second witness reduce to the witness leaf block. -/
theorem witnessY_leaf_of_ge (ds : Symbol → A) (i j : Fin 12) (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) :
    witnessYUnscaled ds i j = witnessLeafBlock ds ⟨i.val-4,by omega⟩ ⟨j.val-4,by omega⟩ := by
  have hp : ¬j.val = (leafParent ⟨i.val-4,by omega⟩).val+1 := by
    have := (leafParent ⟨i.val-4,by omega⟩).isLt
    omega
  simp [witnessYUnscaled,treeAdjacency,hi,hj,hp,show i.val ≠ 0 by omega,show j.val ≠ 0 by omega]

/-- Evaluates a witness cell as the corresponding product of path readouts. -/
theorem witness_cell_evaluate (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (i k : Fin 8) :
    evalPair witnessX (witnessY ds) (cell i k) =
      evalPair witnessX (witnessY ds) (path i)*witnessYUnscaled ds*
        star (evalPair witnessX (witnessY ds) (path k)) := by
  simp only [cell,map_smul,map_mul,pairEval_Y,
    pairEval_star _ _ witnessX_selfadjoint (witnessY_selfadjoint ds hs)]
  rw [← smul_mul_assoc,← mul_smul_comm,witnessY_scale]

set_option maxHeartbeats 1200000 in
/-- Computes the root entry of a witness cell. -/
theorem witness_cell_root (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (i k : Fin 8) :
    (evalPair witnessX (witnessY ds) (cell i k)) 0 0 = witnessPayload ds i k := by
  rw [witness_cell_evaluate ds hs]
  have he : (evalPair witnessX (witnessY ds) (path i)*witnessYUnscaled ds*
        star (evalPair witnessX (witnessY ds) (path k))) 0 0 =
      (interpolationOver (A := A)*witnessLeafBlock ds*(interpolationOver (A := A))ᵀ) i k := by
    simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,witness_root_path]
    norm_num [Fin.sum_univ_succ,witnessY_leaf_of_ge,interpolationOver,
      rational_algebraMap_star,Matrix.transpose_apply]
  rw [he,witnessLeafBlock_recovers]

end PolyCounterexample.TwoVariable
