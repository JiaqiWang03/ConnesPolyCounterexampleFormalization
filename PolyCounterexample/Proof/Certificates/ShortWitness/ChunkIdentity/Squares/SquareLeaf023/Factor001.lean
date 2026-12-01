module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -94618), ([-6, -2], 58324), ([-6, 2], -61377), ([-6, 3], 97670), ([-5, -6], -5785), ([-5, -4], -90635), ([-5, -1], 74202), ([-5, 1], -63854), ([-5, 4], 80287), ([-4, -5], -100929), ([-4, -1], -52739), ([-4, 1], 55792), ([-4, 5], 97877), ([-3, -6], -34781), ([-3, -5], 21453), ([-3, -4], -15669), ([-3, -2], 45629), ([-3, 2], -6278), ([-3, 6], -4570), ([-2, -6], 68619), ([-2, -4], -5785), ([-2, -3], 86556), ([-2, 3], -76208), ([-2, 6], -78967), ([-1, -6], -15669), ([-1, -5], 33275), ([-1, -4], 7098), ([-1, -2], 21453), ([-1, 4], -46449), ([-1, 5], 6076), ([1, -6], 18304), ([1, -5], 6278), ([1, -4], 4570), ([1, -2], -12520), ([1, 2], -21453), ([1, 4], 34781), ([1, 5], -45629), ([1, 6], 15669), ([2, -6], -80287), ([2, -4], 3149), ([2, -3], 63854), ([2, -1], 12520), ([2, 3], -74202), ([2, 4], 5785), ([2, 6], 90635), ([3, -6], 46449), ([3, -5], -12520), ([3, -4], 18304), ([3, -2], -6076), ([3, 2], -33275), ([3, 4], 15669), ([3, 5], -21453), ([3, 6], -7098), ([4, -5], 61377), ([4, -3], -18304), ([4, -2], -3149), ([4, -1], -97670), ([4, 1], 94618), ([4, 5], -58324), ([5, -6], 3149), ([5, -4], 78967), ([5, -3], 12520), ([5, -1], 76208), ([5, 1], -86556), ([5, 4], -68619), ([5, 6], 5785), ([6, -5], -3149), ([6, -3], -55792), ([6, -2], -97877), ([6, -1], -18304), ([6, 2], 100929), ([6, 3], 52739)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor001
