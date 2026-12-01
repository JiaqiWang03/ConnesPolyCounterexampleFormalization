module

public import PolyCounterexample.Proof.Normalization.RelativeCorrection

@[expose] public section
namespace PolyCounterexample.Checked

/-- The relative correction estimate for normalized matrix tuples. -/
theorem relative_correction : RelativeCorrection :=
  Normalization.relative_correction

end PolyCounterexample.Checked
