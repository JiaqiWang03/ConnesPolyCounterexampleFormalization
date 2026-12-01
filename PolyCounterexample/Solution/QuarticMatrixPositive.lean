module

public import PolyCounterexample.Spec.QuarticMatrixPositive
public import PolyCounterexample.Proof.Quartic.MatrixPositive

@[expose] public section
namespace PolyCounterexample.Checked

/-- The quartic polynomial is positive in every matrix dimension. -/
theorem quartic_matrix_positive : Quartic.QuarticMatrixPositive :=
  Quartic.quartic_matrix_positive

end PolyCounterexample.Checked
