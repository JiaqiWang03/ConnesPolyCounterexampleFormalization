module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], 6), ([-6, -3], -96038), ([-6, -2], 66208), ([-6, 2], 12489), ([-6, 3], 17341), ([-5, -6], 19926), ([-5, -4], -114286), ([-5, -1], 82307), ([-5, 1], -39873), ([-5, 4], 71851), ([-4, -5], -96515), ([-4, -1], 13518), ([-4, 1], 65179), ([-4, 5], 17818), ([-3, -6], -126968), ([-3, -5], -11291), ([-3, -4], 41057), ([-3, -2], 42299), ([-3, 2], -26715), ([-3, 6], 111383), ([-2, -6], 83979), ([-2, -4], -6941), ([-2, -3], 70732), ([-2, 3], -113166), ([-2, 6], -41545), ([-1, -6], -5703), ([-1, -5], 110740), ([-1, -4], 44447), ([-1, -2], -54276), ([-1, 4], -28863), ([-1, 5], -126325), ([1, -6], -52603), ([1, -5], -26715), ([1, -4], 111383), ([1, -2], 22837), ([1, 2], -11291), ([1, 4], -126968), ([1, 5], 42299), ([1, 6], 41057), ([2, -6], 71851), ([2, -4], -51365), ([2, -3], -39873), ([2, -1], 42730), ([2, 3], 82307), ([2, 4], 19926), ([2, 6], -114286), ([3, -6], -28863), ([3, -5], 42730), ([3, -4], 17249), ([3, -2], -126325), ([3, 2], 110740), ([3, 4], -5703), ([3, 5], -54276), ([3, 6], 44447), ([4, -5], 12489), ([4, -3], -52603), ([4, -2], 38380), ([4, -1], 17341), ([4, 1], -96038), ([4, 5], 66208), ([5, -6], 38380), ([5, -4], -41545), ([5, -3], 22837), ([5, -1], -113166), ([5, 1], 70732), ([5, 4], 83979), ([5, 6], -6941), ([6, -5], -51365), ([6, -3], 65179), ([6, -2], 17818), ([6, -1], 17249), ([6, 2], -96515), ([6, 3], 13518)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor000
