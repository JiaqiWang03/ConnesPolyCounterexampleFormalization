module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Finish
public import PolyCounterexample.Proof.Spectral.BlueprintShortTransfer

@[expose] public section
namespace PolyCounterexample.Checked

/-- The integer spectral estimate certified by the short integer witness. -/
theorem integer_spectral_estimate : IntegerSpectralEstimate :=
  Blueprint.integerSpectralEstimate_of_shortIntegerCertificate Blueprint.shortIntegerCertificate

end PolyCounterexample.Checked
