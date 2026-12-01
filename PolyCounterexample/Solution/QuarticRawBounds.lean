module

public import PolyCounterexample.Spec.QuarticRawBounds
public import PolyCounterexample.Proof.Quartic.DefectGraph

@[expose] public section
namespace PolyCounterexample.Checked

/-- The trace, residual, selector, and Gram bounds for the raw quartic data. -/
theorem quartic_raw_bounds : Quartic.QuarticRawBounds :=
  fun _ _ xs hxs => ⟨Quartic.q14_trace_energy xs hxs, Quartic.quarticRho_nonnegative xs hxs,
    Quartic.rawResidual_bound xs hxs, Quartic.rawSelector_bound xs hxs,
    Quartic.dictionary_gram_bound xs hxs⟩

end PolyCounterexample.Checked
