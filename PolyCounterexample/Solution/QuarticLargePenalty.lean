module

public import PolyCounterexample.Spec.QuarticLargePenalty
public import PolyCounterexample.Proof.Quartic.LargePenalty

@[expose] public section
namespace PolyCounterexample.Checked

/-- The large-penalty lower bound for the quartic matrix construction. -/
theorem quartic_large_penalty : Quartic.QuarticLargePenalty :=
  Quartic.quartic_large_penalty

end PolyCounterexample.Checked
