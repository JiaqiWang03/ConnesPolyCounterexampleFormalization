module

public import PolyCounterexample.Proof.Quartic.OperatorWitness

@[expose] public section
namespace PolyCounterexample.Checked

/-- The quartic polynomial has the required negative operator evaluation. -/
theorem quartic_negative : Quartic.QuarticNegative :=
  Quartic.quartic_negative

end PolyCounterexample.Checked
