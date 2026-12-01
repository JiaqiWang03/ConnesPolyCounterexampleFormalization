module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualAssembly
public import PolyCounterexample.Proof.Certificates.ShortWitness.KernelIdentity

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

def rawComputedResidual : RawPoly :=
  RawPoly.merge rawBase (RawPoly.scale (-1) rawSquaresPolynomial)

/-- The certificate's base-minus-squares residual equals the evaluated residual packet. -/
theorem certificateResidual_eq_rawResidual :
    certificateResidual weight factor = rawResidualRing :=
  residual_of_packet eval_sortedBase eval_sortedSquares eval_sortedTable packet_identity

end PolyCounterexample.Blueprint.ShortWitness
