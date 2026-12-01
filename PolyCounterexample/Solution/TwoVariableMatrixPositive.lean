module

public import PolyCounterexample.Spec.TwoVariableMatrixPositive
public import PolyCounterexample.Proof.TwoVariable.MatrixPositive

@[expose] public section
namespace PolyCounterexample.Checked

/-- The two-variable polynomial is positive in every matrix dimension. -/
theorem two_variable_matrix_positive : TwoVariable.TwoVariableMatrixPositive :=
  fun _ _ => TwoVariable.psi_matrix_positive

end PolyCounterexample.Checked
