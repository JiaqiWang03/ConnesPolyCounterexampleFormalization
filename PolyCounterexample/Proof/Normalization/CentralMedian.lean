module

public import PolyCounterexample.Proof.Normalization.ConditionalMedianStability
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d]

/-- The anchored conditional median belongs to the center of the ambient algebra. -/
theorem anchored_median_mem_center (C A : StarSubalgebra ℂ (CMatrix d))
    (F : MatrixSubalgebraStarBlocks C)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCA : C ≤ A) (hCZ : C ≤ starSubalgebraCenter A) :
    matrixAnchoredBoundedScale C A F R hCA ∈ starSubalgebraCenter A := by
  apply (mem_starSubalgebraCenter_iff A _).mpr
  refine ⟨(matrixAnchoredBoundedScale_spec C A F R hCA).2.2.1, ?_⟩
  intro Y hY
  rw [matrixAnchoredBoundedScale_eq_median]
  let Q := matrixSubalgebraComplementaryBlocks A R
  let Δ := matrixSubalgebraScale A Q
  let M := matrixSubalgebraConditionalMedian C A F Q hCA
  have hM : M ∈ starSubalgebraCenter A := hCZ ((starSubalgebraCenter_le C)
    (matrixSubalgebraConditionalMedian_center C A F Q hCA))
  have hYΔ : Commute Y Δ := (matrixSubalgebraScale_commutes A Q Y hY).symm
  have hYM : Commute Y M := (mem_starSubalgebraCenter_iff A M).mp hM |>.2 Y hY
  have hinv := matrixCommute_nonsing_inv_right (hYΔ.add_right hYM)
    ((matrixSubalgebraScale_posDef A Q).add (matrixSubalgebraConditionalMedian_posDef C A F Q hCA)).isUnit
  exact (hYΔ.mul_right hinv).eq

end PolyCounterexample.Normalization
