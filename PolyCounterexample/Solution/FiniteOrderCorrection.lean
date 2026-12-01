module

public import PolyCounterexample.Proof.Rigidity.FiniteOrderCorrection

@[expose] public section
namespace PolyCounterexample.Checked

/-- The finite-order correction bound for the rounding construction. -/
theorem finite_order_correction : FiniteOrderCorrection :=
  Rounding.finite_order_correction

end PolyCounterexample.Checked
