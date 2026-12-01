module

public import PolyCounterexample.Proof.Certificates.ShortWitness.StreamingMerge
public import PolyCounterexample.Proof.Certificates.ShortWitness.FastSquare
public import PolyCounterexample.Proof.Certificates.ShortWitness.ArithmeticResidual
public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualSemantics

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

def baseSorted : RawPoly := RawPoly.fastMerge
  (RawPoly.scale (1 / 576) rawDeltaSquared) (RawPoly.scale (-1 / 3456) rawDelta.normalize)

def squaresSorted : RawPoly := RawPoly.balancedSum 12 (rawSquares.map RawPoly.fastWeightedSquare)

def tableSorted : RawPoly :=
  RawPoly.balancedSum 12 (rawResidualClasses.map fun c ↦ (RawPoly.ofResidualClass c).normalize)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 400000 in
/-- Kernel-checkable equality between the sorted base-minus-squares and residual tables. -/
theorem packet_identity :
    RawPoly.fastMerge baseSorted (RawPoly.scale (-1) squaresSorted) = tableSorted := by
  simp only [baseSorted, squaresSorted, tableSorted, RawPoly.fastWeightedSquare,
    RawPoly.fastNormalize, RawPoly.fastMerge_eq_streamMerge, RawPoly.balancedSum_eq_streamBalancedSum]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
