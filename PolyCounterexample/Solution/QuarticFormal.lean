module

public import PolyCounterexample.Spec.QuarticFormal
public import PolyCounterexample.Proof.Quartic.FormalPresentation

@[expose] public section
namespace PolyCounterexample.Checked

/-- The formal presentation associated with the quartic construction. -/
theorem quartic_formal : Quartic.QuarticFormalPresentation :=
  Quartic.quartic_formal_presentation

end PolyCounterexample.Checked
