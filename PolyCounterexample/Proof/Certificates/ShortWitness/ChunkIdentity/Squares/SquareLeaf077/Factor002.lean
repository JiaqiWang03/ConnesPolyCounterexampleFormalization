module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor002

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -125821), ([-6, -2], 227650), ([-6, 2], 96625), ([-6, 3], -198454), ([-5, -6], -8329), ([-5, -4], -198152), ([-5, -1], 85212), ([-5, 1], 143068), ([-5, 4], -30128), ([-4, -5], 184606), ([-4, -1], -90681), ([-4, 1], -233594), ([-4, 5], 139669), ([-3, -6], -94895), ([-3, -5], -44071), ([-3, -4], 52400), ([-3, -2], 70866), ([-3, 2], 208764), ([-3, 6], -184735), ([-2, -6], -155107), ([-2, -4], -8329), ([-2, -3], 35295), ([-2, 3], 192984), ([-2, 6], -73172), ([-1, -6], 52400), ([-1, -5], 120782), ([-1, -4], -59755), ([-1, -2], -44071), ([-1, 4], -219874), ([-1, 5], 158847), ([1, -6], 3874), ([1, -5], -208764), ([1, -4], 184735), ([1, -2], 4456), ([1, 2], 44071), ([1, 4], 94895), ([1, 5], -70866), ([1, 6], -52400), ([2, -6], 30128), ([2, -4], -47945), ([2, -3], -143068), ([2, -1], -4456), ([2, 3], -85212), ([2, 4], 8329), ([2, 6], 198152), ([3, -6], 219874), ([3, -5], 4456), ([3, -4], 3874), ([3, -2], -158847), ([3, 2], -120782), ([3, 4], -52400), ([3, 5], 44071), ([3, 6], 59755), ([4, -5], -96625), ([4, -3], -3874), ([4, -2], 47945), ([4, -1], 198454), ([4, 1], 125821), ([4, 5], -227650), ([5, -6], -47945), ([5, -4], 73172), ([5, -3], -4456), ([5, -1], -192984), ([5, 1], -35295), ([5, 4], 155107), ([5, 6], 8329), ([6, -5], 47945), ([6, -3], 233594), ([6, -2], -139669), ([6, -1], -3874), ([6, 2], -184606), ([6, 3], 90681)] }

theorem blockProduct_split (p q : RawPoly) :
    RawPoly.blockProduct p q = RawPoly.streamMerge
      (RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8 q) 7
        (p.take (p.length / 2)))
      (RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8 q) 7
        (p.drop (p.length / 2))) := by
  cases p with
  | nil => simp [RawPoly.blockProduct, RawPoly.blockSum, RawPoly.streamMerge]
  | cons a p =>
    cases p with
    | nil => simp [RawPoly.blockProduct, RawPoly.blockSum, RawPoly.streamMerge]
    | cons b rest => rfl

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor002
