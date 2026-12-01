module

public import PolyCounterexample.Spec.QuarticSeparation
public import PolyCounterexample.Proof.Quartic.Separation

@[expose] public section
namespace PolyCounterexample.Checked

/-- The separation estimate for the two quartic polynomials. -/
theorem quartic_separation : Quartic.QuarticSeparation :=
  Quartic.quartic_separation

end PolyCounterexample.Checked
