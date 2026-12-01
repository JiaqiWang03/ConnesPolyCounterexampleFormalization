module

public import PolyCounterexample.Proof.Normalization.CenterInvariance

@[expose] public section
namespace PolyCounterexample.Checked

/-- The center-invariance bound used in quantitative normalization. -/
theorem center_invariance_estimate : CenterInvarianceEstimate :=
  Normalization.center_invariance_estimate

end PolyCounterexample.Checked
