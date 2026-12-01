module

public import PolyCounterexample.Spec.QuarticSelectorEstimate
public import PolyCounterexample.Proof.Quartic.SelectorEstimate

@[expose] public section
namespace PolyCounterexample.Checked

/-- The abstract selector estimate underlying the quartic separation argument. -/
theorem quartic_selector_estimate : Quartic.QuarticSelectorEstimate :=
  Quartic.quartic_selector_estimate

end PolyCounterexample.Checked
