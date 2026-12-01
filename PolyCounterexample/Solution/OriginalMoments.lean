module

public import PolyCounterexample.Proof.OperatorAlgebra.OriginalMoments

@[expose] public section
namespace PolyCounterexample.Checked

/-- The original moments satisfy the polynomial obstruction. -/
theorem original_moment_obstruction : OriginalMomentObstruction :=
  PolyCounterexample.original_moment_obstruction

/-- The original moments are not approximable by matrix moments. -/
theorem original_not_matrix_approximable : ¬ MatrixMomentApproximation originalMoments :=
  PolyCounterexample.original_not_matrix_approximable

end PolyCounterexample.Checked
