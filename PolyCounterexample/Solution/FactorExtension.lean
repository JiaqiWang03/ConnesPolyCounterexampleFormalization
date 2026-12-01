module

public import PolyCounterexample.Proof.TwoVariable.FactorWitness

@[expose] public section
namespace PolyCounterexample.Checked

/-- The specified factor extends to the required quartic and group witnesses. -/
theorem factor_extension : FactorExtension :=
  PolyCounterexample.factor_extension

end PolyCounterexample.Checked
