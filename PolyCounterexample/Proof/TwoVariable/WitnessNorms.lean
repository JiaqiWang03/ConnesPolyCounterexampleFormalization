module

public import PolyCounterexample.Proof.TwoVariable.WitnessLeafBounds
public import PolyCounterexample.Proof.Algebra.CStarMatrixBounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  [NormedAlgebra ℚ A]

private theorem algebraMap_rat_norm (q : ℚ) : ‖algebraMap ℚ A q‖ = |(q:ℝ)| := by
  have he : algebraMap ℚ A q = q • (1:A) := by rw [Algebra.smul_def,mul_one]
  rw [he,norm_smul,norm_one,mul_one,← Rat.norm_cast_real,Real.norm_eq_abs]

/-- Bounds each unscaled second-witness entry by its tree and leaf-block contributions. -/
theorem witnessYUnscaled_entry_bound (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) (i j : Fin 12) :
    ‖witnessYUnscaled ds i j‖ ≤ |(treeAdjacency i j:ℝ)|+(if 4 ≤ i.val ∧ 4 ≤ j.val then 900 else 0) := by
  unfold witnessYUnscaled
  refine (norm_add_le _ _).trans ?_
  rw [algebraMap_rat_norm]
  apply add_le_add (le_refl _)
  split_ifs <;> first | exact witnessLeafBlock_entry_norm ds hd _ _ | simp_all

set_option maxHeartbeats 800000 in
/-- The sum of all unscaled second-witness entry norms is at most 57622. -/
theorem witnessYUnscaled_total_bound (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) :
    (∑ j : Fin 12, ∑ i : Fin 12, ‖witnessYUnscaled ds i j‖) ≤ 57622 := by
  calc
    _ ≤ ∑ j : Fin 12, ∑ i : Fin 12,
        (|(treeAdjacency i j:ℝ)|+(if 4 ≤ i.val ∧ 4 ≤ j.val then 900 else 0)) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => witnessYUnscaled_entry_bound ds hd i j))
    _ ≤ 57622 := by norm_num [treeAdjacency,leafParent,Fin.sum_univ_succ]

/-- The second witness matrix is a contraction. -/
theorem witnessY_contraction (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) :
    ‖CStarMatrix.ofMatrix (witnessY ds)‖ ≤ 1 := by
  have hS : ‖CStarMatrix.ofMatrix (witnessYUnscaled ds)‖ ≤ 57622 :=
    (cstarMatrix_norm_le_sum _).trans (witnessYUnscaled_total_bound ds hd)
  have he : CStarMatrix.ofMatrix (witnessY ds) =
      (2^16:ℚ)⁻¹ • CStarMatrix.ofMatrix (witnessYUnscaled ds) := rfl
  rw [he,← Rat.cast_smul_eq_qsmul ℂ,norm_smul]
  norm_num
  linarith

/-- Diagonal blocks retain the norm bound of the scalar spectrum. -/
def diagonalCStarHom : (Fin 12 → A) →⋆ₐ[ℂ] CStarMatrix (Fin 12) (Fin 12) A where
  __ := (CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv.toAlgHom).comp (Matrix.diagonalAlgHom ℂ)
  map_star' x := by
    change Matrix.diagonal (star x) = (Matrix.diagonal x)ᴴ
    rw [Matrix.diagonal_conjTranspose]

/-- The first witness matrix is a contraction. -/
theorem witnessX_contraction : ‖CStarMatrix.ofMatrix (witnessX:Matrix (Fin 12) (Fin 12) A)‖ ≤ 1 := by
  have h := NonUnitalStarAlgHom.norm_apply_le (diagonalCStarHom (A := A)) (fun i => algebraMap ℚ A (blockEigenvalue i))
  refine h.trans ?_
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [algebraMap_rat_norm]
  fin_cases i <;> norm_num [blockEigenvalue]

end PolyCounterexample.TwoVariable
