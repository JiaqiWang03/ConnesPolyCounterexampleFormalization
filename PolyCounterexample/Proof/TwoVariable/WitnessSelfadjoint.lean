module

public import PolyCounterexample.Proof.TwoVariable.WitnessPayload
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Embedded rational scalars are selfadjoint. -/
theorem rational_algebraMap_star (q : ℚ) : star (algebraMap ℚ A q) = algebraMap ℚ A q := by
  have he : algebraMap ℚ A q = q • (1:A) := by rw [Algebra.smul_def,mul_one]
  rw [he,star_smul,star_trivial,star_one]

/-- The first witness matrix is selfadjoint. -/
theorem witnessX_selfadjoint : star (witnessX:Matrix (Fin 12) (Fin 12) A) = witnessX := by
  rw [witnessX,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact rational_algebraMap_star _

/-- The tree adjacency coefficients are symmetric. -/
theorem treeAdjacency_symmetric (i j : Fin 12) : treeAdjacency j i = treeAdjacency i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The unscaled second witness is selfadjoint for selfadjoint dictionary values. -/
theorem witnessYUnscaled_selfadjoint (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) :
    star (witnessYUnscaled ds) = witnessYUnscaled ds := by
  have hleaf := witnessLeafBlock_hermitian ds hs
  ext i j
  change star (witnessYUnscaled ds j i) = witnessYUnscaled ds i j
  unfold witnessYUnscaled
  rw [star_add,rational_algebraMap_star,treeAdjacency_symmetric]
  congr 1
  by_cases hi : 4 ≤ i.val <;> by_cases hj : 4 ≤ j.val
  · simp only [dif_pos hi,dif_pos hj]
    exact congrFun (congrFun hleaf ⟨i.val-4,by omega⟩) ⟨j.val-4,by omega⟩
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]

/-- The second witness is selfadjoint for selfadjoint dictionary values. -/
theorem witnessY_selfadjoint (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) :
    star (witnessY ds) = witnessY ds := by
  simp only [witnessY,star_smul,star_trivial,witnessYUnscaled_selfadjoint ds hs]

end PolyCounterexample.TwoVariable
