module

public import PolyCounterexample.Proof.Matrix.BlueprintDownstream
public import PolyCounterexample.Proof.Normalization.BlueprintMedianComparison

@[expose] public section
namespace PolyCounterexample.Checked

/-- Theorem 5.10, with the fixed polynomial and all positive matrix dimensions. -/
theorem matrix_positive : MatrixPositive :=
  matrix_positive_of_blueprint_normalization Blueprint.quantitative_normalization_unconditional

end PolyCounterexample.Checked
