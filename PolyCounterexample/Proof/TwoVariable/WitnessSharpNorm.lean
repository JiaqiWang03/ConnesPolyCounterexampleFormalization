module

public import PolyCounterexample.Proof.TwoVariable.WitnessNorms
public import PolyCounterexample.Proof.Algebra.CStarMatrixPermutation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  [NormedAlgebra ℚ A]

/-- Cyclic shifts of the eight leaves, fixing the four nonleaf vertices. -/
def leafShift (k : Fin 8) : Equiv.Perm (Fin 12) where
  toFun i := if h : i.val < 4 then i else ⟨(i.val-4+k.val)%8+4,by omega⟩
  invFun i := if h : i.val < 4 then i else ⟨(i.val-4+8-k.val)%8+4,by omega⟩
  left_inv := by intro i; fin_cases k <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases k <;> fin_cases i <;> decide

/-- The diagonal coefficient family associated with a cyclic leaf shift. -/
def leafDiagonal (ds : Symbol → A) (k : Fin 8) (i : Fin 12) : A :=
  if hi : 4 ≤ i.val then witnessLeafBlock ds ⟨i.val-4,by omega⟩ ⟨(i.val-4+k.val)%8,by omega⟩ else 0

/-- The matrix band associated with a cyclic leaf shift. -/
def leafBand (ds : Symbol → A) (k : Fin 8) : Matrix (Fin 12) (Fin 12) A :=
  Matrix.diagonal (leafDiagonal ds k)*(leafShift k).permMatrix A

/-- Each shifted leaf band has norm bounded by the explicit payload estimate. -/
theorem leafBand_norm (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) (k : Fin 8) :
    ‖CStarMatrix.ofMatrix (leafBand ds k)‖ ≤ 900 := by
  apply cstarWeightedPermutation_norm_le _ _ (by norm_num)
  intro i
  dsimp only [leafDiagonal]
  split_ifs
  · exact witnessLeafBlock_entry_norm ds hd _ _
  · simp

/-- The tree adjacency matrix with coefficients embedded into the scalar algebra. -/
def treeMatrix : Matrix (Fin 12) (Fin 12) A := fun i j => algebraMap ℚ A (treeAdjacency i j)

set_option maxHeartbeats 1800000 in
/-- Decomposes the unscaled second witness into its tree part and shifted leaf bands. -/
theorem witnessYUnscaled_bands (ds : Symbol → A) :
    witnessYUnscaled ds = treeMatrix+
      ∑ k : Fin 8, leafBand ds k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessYUnscaled,treeMatrix,leafBand,Matrix.diagonal_mul,leafDiagonal,leafShift,
      Equiv.Perm.permMatrix,PEquiv.toMatrix,Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
/-- The embedded tree adjacency matrix satisfies the stated norm bound. -/
theorem treeAdjacency_norm_le :
    ‖CStarMatrix.ofMatrix (treeMatrix (A := A))‖ ≤ 22 := by
  refine (cstarMatrix_norm_le_sum _).trans ?_
  change (∑ j : Fin 12, ∑ i : Fin 12, ‖algebraMap ℚ A (treeAdjacency i j)‖) ≤ 22
  norm_num [treeAdjacency,leafParent,Fin.sum_univ_succ]

/-- The band decomposition gives a sharp norm bound for the unscaled second witness. -/
theorem witnessYUnscaled_sharp_norm (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) :
    ‖CStarMatrix.ofMatrix (witnessYUnscaled ds)‖ ≤ 7222 := by
  have he : CStarMatrix.ofMatrix (witnessYUnscaled ds) =
      CStarMatrix.ofMatrix (treeMatrix (A := A))+
      ∑ k : Fin 8, CStarMatrix.ofMatrix (leafBand ds k) :=
    congrArg CStarMatrix.ofMatrix (witnessYUnscaled_bands ds)
  rw [he]
  apply (norm_add_le _ _).trans
  have ht := treeAdjacency_norm_le (A := A)
  have hb : ‖∑ k : Fin 8, CStarMatrix.ofMatrix (leafBand ds k)‖ ≤ 7200 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k : Fin 8, (900:ℝ) := Finset.sum_le_sum (fun k _ => leafBand_norm ds hd k)
      _ = _ := by norm_num
  linarith

/-- The paper's numerical bound, derived from a slightly stronger band estimate. -/
theorem witnessY_original_norm_bound (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) :
    ‖CStarMatrix.ofMatrix (witnessY ds)‖ ≤ 7921/65536 := by
  have h := witnessYUnscaled_sharp_norm ds hd
  change ‖(2^16:ℚ)⁻¹ • CStarMatrix.ofMatrix (witnessYUnscaled ds)‖ ≤ _
  rw [← Rat.cast_smul_eq_qsmul ℂ,norm_smul]
  norm_num
  linarith

end PolyCounterexample.TwoVariable
