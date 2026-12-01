module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteAlgebra
public import PolyCounterexample.Proof.OperatorAlgebra.FiniteTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The group von Neumann algebra viewed as a C-star algebra on its subtype. -/
abbrev FactorAlgebra (G : Type*) [Group G] := (groupVonNeumann G).toStarSubalgebra

/-- The trace two-norm of an element of the group von Neumann algebra. -/
def factorTwoNorm (x : FactorAlgebra G) : ℝ := ‖(x : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1)‖

/-- The trace two-norm is nonnegative. -/
theorem factorTwoNorm_nonneg (x : FactorAlgebra G) : 0 ≤ factorTwoNorm x := norm_nonneg _

/-- The zero element has zero trace two-norm. -/
theorem factorTwoNorm_zero : factorTwoNorm (0 : FactorAlgebra G) = 0 := by simp [factorTwoNorm]

/-- Negation preserves the trace two-norm. -/
theorem factorTwoNorm_neg (x : FactorAlgebra G) : factorTwoNorm (-x) = factorTwoNorm x := by simp [factorTwoNorm]

/-- The trace two-norm satisfies the triangle inequality. -/
theorem factorTwoNorm_add (x y : FactorAlgebra G) : factorTwoNorm (x+y) ≤ factorTwoNorm x+factorTwoNorm y := norm_add_le _ _

/-- The trace two-norm scales by the norm of a complex scalar. -/
theorem factorTwoNorm_smul (c : ℂ) (x : FactorAlgebra G) : factorTwoNorm (c • x) = ‖c‖*factorTwoNorm x := by
  change ‖c • (x : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1)‖ = _
  exact norm_smul c _

/-- The adjoint preserves the trace two-norm. -/
theorem factorTwoNorm_star (x : FactorAlgebra G) : factorTwoNorm (star x) = factorTwoNorm x := by
  apply (sq_eq_sq₀ (factorTwoNorm_nonneg _) (factorTwoNorm_nonneg _)).mp
  change ‖(star (x : GroupHilbert G →L[ℂ] GroupHilbert G)) (delta 1)‖^2 = _
  rw [← regularTrace_square,star_star,groupVonNeumann_trace_commute x.property (star_mem x.property),
    regularTrace_square]
  rfl

/-- Left multiplication is bounded by the operator norm in the trace two-norm. -/
theorem factorTwoNorm_mul_left (x y : FactorAlgebra G) : factorTwoNorm (x*y) ≤ ‖x‖*factorTwoNorm y :=
  (x : GroupHilbert G →L[ℂ] GroupHilbert G).le_opNorm _

/-- Right multiplication is bounded by the operator norm in the trace two-norm. -/
theorem factorTwoNorm_mul_right (x y : FactorAlgebra G) : factorTwoNorm (x*y) ≤ ‖y‖*factorTwoNorm x := by
  rw [← factorTwoNorm_star (x*y),star_mul]
  exact (factorTwoNorm_mul_left (star y) (star x)).trans_eq (by rw [norm_star,factorTwoNorm_star])

/-- The trace two-norm is bounded by the operator norm. -/
theorem factorTwoNorm_le_norm (x : FactorAlgebra G) : factorTwoNorm x ≤ ‖x‖ := by
  change ‖(x : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1)‖ ≤ ‖(x : GroupHilbert G →L[ℂ] GroupHilbert G)‖
  simpa only [delta_norm,mul_one] using (x : GroupHilbert G →L[ℂ] GroupHilbert G).le_opNorm (delta 1)

/-- The canonical trace restricted to the intrinsic group factor algebra. -/
def factorTrace : FactorAlgebra G →ₗ[ℂ] ℂ := regularTrace.comp (groupVonNeumann G).toStarSubalgebra.subtype.toLinearMap

/-- The canonical trace is bounded by the trace two-norm. -/
theorem factorTrace_norm_le_twoNorm (x : FactorAlgebra G) : ‖factorTrace x‖ ≤ factorTwoNorm x := by
  exact (norm_inner_le_norm (𝕜 := ℂ) (delta (1:G)) ((x : GroupHilbert G →L[ℂ] GroupHilbert G) (delta 1))).trans_eq
    (by rw [delta_norm,one_mul]; rfl)

/-- The canonical trace is bounded by the operator norm. -/
theorem factorTrace_norm_le (x : FactorAlgebra G) : ‖factorTrace x‖ ≤ ‖x‖ :=
  (factorTrace_norm_le_twoNorm x).trans (factorTwoNorm_le_norm x)

end PolyCounterexample.GroupModel
