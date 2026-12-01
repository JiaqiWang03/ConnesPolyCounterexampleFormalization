module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor002

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], 6), ([-6, -3], 91841), ([-6, -2], 26850), ([-6, 2], 14011), ([-6, 3], -132702), ([-5, -6], 9518), ([-5, -4], 45518), ([-5, -1], 73395), ([-5, 1], -126784), ([-5, 4], 7871), ([-4, -5], 91706), ([-4, -1], 11983), ([-4, 1], 28878), ([-4, 5], -132567), ([-3, -6], 41939), ([-3, -5], -59384), ([-3, -4], 15480), ([-3, -2], 62106), ([-3, 2], -123072), ([-3, 6], 19026), ([-2, -6], 73039), ([-2, -4], -60311), ([-2, -3], 6066), ([-2, 3], 47323), ([-2, 6], -126428), ([-1, -6], -59962), ([-1, -5], 17354), ([-1, -4], 61884), ([-1, -2], 25340), ([-1, 4], -122850), ([-1, 5], 43611), ([1, -6], 29688), ([1, -5], -123072), ([1, -4], 19026), ([1, -2], 14215), ([1, 2], -59384), ([1, 4], 41939), ([1, 5], 62106), ([1, 6], 15480), ([2, -6], 7871), ([2, -4], 30038), ([2, -3], -126784), ([2, -1], 19828), ([2, 3], 73395), ([2, 4], 9518), ([2, 6], 45518), ([3, -6], -122850), ([3, -5], 19828), ([3, -4], 14793), ([3, -2], 43611), ([3, 2], 17354), ([3, 4], -59962), ([3, 5], 25340), ([3, 6], 61884), ([4, -5], 14011), ([4, -3], 29688), ([4, -2], 20756), ([4, -1], -132702), ([4, 1], 91841), ([4, 5], 26850), ([5, -6], 20756), ([5, -4], -126428), ([5, -3], 14215), ([5, -1], 47323), ([5, 1], 6066), ([5, 4], 73039), ([5, 6], -60311), ([6, -5], 30038), ([6, -3], 28878), ([6, -2], -132567), ([6, -1], 14793), ([6, 2], 91706), ([6, 3], 11983)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor002
