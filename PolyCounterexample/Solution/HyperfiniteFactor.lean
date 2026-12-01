module

public import PolyCounterexample.Proof.OperatorAlgebra.Hyperfiniteness

public section
namespace PolyCounterexample.Checked

/-- The concrete operator-algebra witness is a hyperfinite factor. -/
theorem concrete_hyperfinite_factor : ConcreteHyperfiniteFactor :=
  HyperfiniteModel.concrete_hyperfinite_factor

/-- Matrix moments approximate the moments of the concrete factor witness. -/
theorem concrete_factor_matrix_moments : ConcreteFactorMatrixMoments :=
  HyperfiniteModel.concrete_factor_matrix_moments

end PolyCounterexample.Checked
