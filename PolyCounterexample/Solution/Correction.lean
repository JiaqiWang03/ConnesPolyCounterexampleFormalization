module

public import PolyCounterexample.Proof.Spectral.SpectralCorrection

@[expose] public section
namespace PolyCounterexample.Checked

/-- The spectral correction estimate for approximately commuting matrices. -/
theorem spectral_correction_estimate : SpectralCorrectionEstimate :=
  Spectral.spectral_correction_estimate

end PolyCounterexample.Checked
