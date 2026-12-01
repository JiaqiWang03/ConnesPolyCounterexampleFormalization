module

public import PolyCounterexample.Proof.Matrix.Trace
public import ThomGame.Analysis.NormalizedTraceBounds
import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public noncomputable section
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace PolyCounterexample

/-- The two concrete matrix representations have exactly the same operations. -/
def matrixEquiv (d : ℕ) : ThomGame.Analysis.CMatrix d ≃⋆ₐ[ℂ] Mat d :=
  { CStarMatrix.ofMatrixRingEquiv with
    map_smul' := fun _ _ => rfl
    map_star' := fun _ => rfl }

/-- C*-algebra uniqueness of the norm identifies the Euclidean operator norm
with the norm used in the fixed matrix-positivity statement. -/
theorem matrixEquiv_norm (d : ℕ) (a : ThomGame.Analysis.CMatrix d) :
    ‖matrixEquiv d a‖ = ThomGame.Analysis.matrixOpNorm a :=
  StarAlgEquiv.norm_map (matrixEquiv d) a

/-- The concrete matrix equivalence preserves matrix traces. -/
theorem matrixEquiv_trace (d : ℕ) (a : ThomGame.Analysis.CMatrix d) :
    normalizedTrace (matrixEquiv d a) = ThomGame.Analysis.normalizedTrace a := by
  change (d : ℂ)⁻¹ * Matrix.trace a = Matrix.trace a / (d : ℂ)
  rw [div_eq_mul_inv, mul_comm]

end PolyCounterexample
