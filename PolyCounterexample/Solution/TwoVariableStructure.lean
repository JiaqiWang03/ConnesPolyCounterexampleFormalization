module

public import PolyCounterexample.Spec.TwoVariableStructure
public import PolyCounterexample.Proof.TwoVariable.Structure

@[expose] public section
namespace PolyCounterexample.Checked

/-- The two-variable polynomial has the required Hermitian structure and support data. -/
theorem two_variable_structure : TwoVariable.TwoVariableStructure :=
  TwoVariable.two_variable_structure

end PolyCounterexample.Checked
