module

public import PolyCounterexample.Proof.Quartic.AnalyticWeakSeparation
public import PolyCounterexample.Proof.Quartic.CompletedWeakSeparation

@[expose] public section
namespace PolyCounterexample.Checked

/-- The quartic construction satisfies analytic weak separation. -/
theorem analytic_weak_separation : Quartic.AnalyticWeakSeparation :=
  Quartic.analytic_weak_separation

/-- The completed weak-separation estimate for the quartic construction. -/
theorem completed_weak_separation : Quartic.CompletedWeakSeparation :=
  Quartic.completed_weak_separation

end PolyCounterexample.Checked
