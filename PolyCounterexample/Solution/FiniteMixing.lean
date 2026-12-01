module

public import PolyCounterexample.Proof.Normalization.FiniteMixing

@[expose] public section
namespace PolyCounterexample.Checked

/-- The finite mixing estimate used in the normalization argument. -/
theorem finite_mixing_estimate : FiniteMixingEstimate :=
  Normalization.finite_mixing_estimate

end PolyCounterexample.Checked
