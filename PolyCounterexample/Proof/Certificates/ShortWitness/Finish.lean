module

public import PolyCounterexample.Proof.Certificates.ShortWitness.FromResidual
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity

@[expose] public section
namespace PolyCounterexample.Blueprint

/-- The fully checked explicit short integer certificate. -/
theorem shortIntegerCertificate : ShortIntegerCertificate :=
  shortIntegerCertificate_of_residual
    ShortWitness.ChunkIdentity.chunked_certificateResidual_eq_rawResidual

#print axioms shortIntegerCertificate

end PolyCounterexample.Blueprint
