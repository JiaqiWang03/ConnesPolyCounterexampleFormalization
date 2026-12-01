module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open CStarMatrix WithCStarModule
variable {m n A : Type*} [Fintype m] [Fintype n]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A direct bound by all block-entry norms, for arbitrary C*-algebra
entries and the actual C*-matrix operator norm. -/
theorem cstarMatrix_norm_le_sum (M : CStarMatrix m n A) : ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [CStarMatrix.toCLM_apply_eq_sum,Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

end PolyCounterexample
