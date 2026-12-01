module

public import PolyCounterexample.Proof.Algebra.CStarMatrixBounds
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open Matrix
variable {n A : Type*} [Fintype n] [DecidableEq n]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Embeds scalar families as diagonal C*-matrices. -/
def cstarDiagonalHom : (n → A) →⋆ₐ[ℂ] CStarMatrix n n A where
  __ := CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
  map_star' x := by
    change Matrix.diagonal (star x) = (Matrix.diagonal x)ᴴ
    rw [Matrix.diagonal_conjTranspose]

/-- A diagonal C*-matrix has norm bounded by the supremum of its scalar norms. -/
theorem cstarDiagonal_norm_le (d : n → A) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖CStarMatrix.ofMatrix (Matrix.diagonal d)‖ ≤ C :=
  (NonUnitalStarAlgHom.norm_apply_le (cstarDiagonalHom (n := n) (A := A)) d).trans
    ((pi_norm_le_iff_of_nonneg hC).mpr hd)

/-- Permutation matrices over contractions have norm at most one. -/
theorem cstarPermutation_norm_le (e : Equiv.Perm n) :
    ‖CStarMatrix.ofMatrix (e.permMatrix A)‖ ≤ 1 := by
  nontriviality CStarMatrix n n A
  let P : CStarMatrix n n A := CStarMatrix.ofMatrix (e.permMatrix A)
  have he : star P*P = 1 := by
    change (e.permMatrix A)ᴴ*e.permMatrix A = 1
    rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
    simp
  have hn : ‖P‖*‖P‖ = 1 := by rw [← CStarRing.norm_star_mul_self,he,norm_one]
  change ‖P‖ ≤ 1
  nlinarith [norm_nonneg P]

/-- Weighted permutation matrices with contractive entries have norm at most one. -/
theorem cstarWeightedPermutation_norm_le (e : Equiv.Perm n) (d : n → A)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖CStarMatrix.ofMatrix (Matrix.diagonal d*e.permMatrix A)‖ ≤ C := by
  change ‖CStarMatrix.ofMatrix (Matrix.diagonal d)*CStarMatrix.ofMatrix (e.permMatrix A)‖ ≤ C
  exact (norm_mul_le _ _).trans ((mul_le_mul (cstarDiagonal_norm_le d hC hd)
    (cstarPermutation_norm_le e) (norm_nonneg _) hC).trans_eq (mul_one C))

end PolyCounterexample
