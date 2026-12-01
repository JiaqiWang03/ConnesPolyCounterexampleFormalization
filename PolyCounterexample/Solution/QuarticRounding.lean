module

public import PolyCounterexample.Spec.QuarticRounding
public import PolyCounterexample.Proof.Quartic.Rounding

@[expose] public section
namespace PolyCounterexample.Checked

/-- The rounding estimate for the quartic matrix construction. -/
theorem quartic_rounding : Quartic.QuarticRounding :=
  Quartic.quartic_rounding

end PolyCounterexample.Checked
