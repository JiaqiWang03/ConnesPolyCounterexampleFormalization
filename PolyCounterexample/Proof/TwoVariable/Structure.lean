module

public import PolyCounterexample.Spec.TwoVariableStructure
public import PolyCounterexample.Proof.TwoVariable.EncodingDegree
public import PolyCounterexample.Proof.TwoVariable.Integrality

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- Packages selfadjointness, integrality, and the degree bound for `psi`. -/
theorem two_variable_structure : TwoVariableStructure := ⟨psi_star,psi_integer,psi_degree⟩

end PolyCounterexample.TwoVariable
