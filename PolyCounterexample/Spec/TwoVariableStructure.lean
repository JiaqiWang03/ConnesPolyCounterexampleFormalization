module

public import PolyCounterexample.Spec.TwoVariable
public import PolyCounterexample.Spec.IntegerCoefficients
public import PolyCounterexample.Spec.MultiDegree

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- The exact polynomial (B.8) has the algebraic properties in Theorem B.1.
The positive and negative trace bounds are separate remaining assertions. -/
def TwoVariableStructure : Prop :=
  star psi = psi ∧ HasIntegerCoefficients psi ∧ MultiDegreeLE psi 48

end PolyCounterexample.TwoVariable
