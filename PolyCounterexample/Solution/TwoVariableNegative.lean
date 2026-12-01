module

public import PolyCounterexample.Proof.TwoVariable.OperatorWitness

@[expose] public section
namespace PolyCounterexample.Checked

/-- The two-variable polynomial has the required negative operator evaluation. -/
theorem two_variable_negative : TwoVariable.TwoVariableOperatorNegative :=
  TwoVariable.two_variable_operator_negative

end PolyCounterexample.Checked
