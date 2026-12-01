module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf017.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6], 289), ([-5], -415), ([-4], -289), ([-3], -374), ([-2], 415), ([-1], 374), ([1], -374), ([2], -415), ([3], 374), ([4], 289), ([5], 415), ([6], -289), ([-6, -6], 5594), ([-6, -4], -12416), ([-6, -3], -80426), ([-6, -2], -18690), ([-6, 2], -38213), ([-6, 3], 23523), ([-6, 4], -18214), ([-5, -6], -11074), ([-5, -5], -8024), ([-5, -4], 40514), ([-5, -2], 17811), ([-5, -1], 85567), ([-5, 1], -3938), ([-5, 2], 26128), ([-5, 4], 41115), ([-4, -6], 12416), ([-4, -5], -24257), ([-4, -4], -5594), ([-4, -1], 32743), ([-4, 1], 24160), ([-4, 5], 81160), ([-4, 6], 18214), ([-3, -6], 82376), ([-3, -5], -69484), ([-3, -4], -58411), ([-3, -3], -7227), ([-3, -2], 51376), ([-3, -1], 16042), ([-3, 1], 23533), ([-3, 2], 22145), ([-3, 6], -8854), ([-2, -6], 2433), ([-2, -5], -17811), ([-2, -4], 11074), ([-2, -3], -52328), ([-2, -2], 8024), ([-2, 3], -29301), ([-2, 5], -26128), ([-2, 6], -84062), ([-1, -6], 58411), ([-1, -5], -84616), ([-1, -4], -34693), ([-1, -3], -16042), ([-1, -2], 69484), ([-1, -1], 7227), ([-1, 3], -23533), ([-1, 4], -38828), ([-1, 5], 11094), ([1, -6], -7443), ([1, -5], 22145), ([1, -4], -8854), ([1, -3], 23533), ([1, -2], 3631), ([1, 1], -7227), ([1, 2], -69484), ([1, 3], 16042), ([1, 4], 82376), ([1, 5], 51376), ([1, 6], -58411), ([2, -6], 41115), ([2, -5], 26128), ([2, -4], -62042), ([2, -3], -3938), ([2, -1], -3631), ([2, 2], -8024), ([2, 3], 85567), ([2, 4], -11074), ([2, 5], 17811), ([2, 6], 40514), ([3, -6], -38828), ([3, -5], -3631), ([3, -4], 7443), ([3, -2], 11094), ([3, -1], -23533), ([3, 1], -16042), ([3, 2], -84616), ([3, 3], 7227), ([3, 4], 58411), ([3, 5], 69484), ([3, 6], -34693), ([4, -6], -18214), ([4, -5], -38213), ([4, -3], -7443), ([4, -2], 62042), ([4, -1], 23523), ([4, 1], -80426), ([4, 4], 5594), ([4, 5], -18690), ([4, 6], -12416), ([5, -6], 62042), ([5, -4], -84062), ([5, -3], 3631), ([5, -2], -26128), ([5, -1], -29301), ([5, 1], -52328), ([5, 2], -17811), ([5, 4], 2433), ([5, 5], 8024), ([5, 6], 11074), ([6, -5], -62042), ([6, -4], 18214), ([6, -3], 24160), ([6, -2], 81160), ([6, -1], 7443), ([6, 2], -24257), ([6, 3], 32743), ([6, 4], 12416), ([6, 6], -5594)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf017.Factor000
