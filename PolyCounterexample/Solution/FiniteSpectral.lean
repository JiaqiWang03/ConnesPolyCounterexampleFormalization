module

public import PolyCounterexample.Proof.Spectral.FiniteSpectral

@[expose] public section
namespace PolyCounterexample.Checked

/-- The finite-dimensional spectral estimate for the correction argument. -/
theorem finite_spectral_estimate : FiniteSpectralEstimate :=
  Spectral.finite_spectral_estimate

end PolyCounterexample.Checked
