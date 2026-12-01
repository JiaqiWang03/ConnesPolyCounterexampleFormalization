module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], 229228), ([-6, -2], -130431), ([-6, 2], -216179), ([-6, 3], 117381), ([-5, -6], 38051), ([-5, -4], -4326), ([-5, -1], -43717), ([-5, 1], 135633), ([-5, 4], -87590), ([-4, -5], -180753), ([-4, -1], 243377), ([-4, 1], 103232), ([-4, 5], -165856), ([-3, -6], -237324), ([-3, -5], -36341), ([-3, -4], -1709), ([-3, -2], 172421), ([-3, 2], 154491), ([-3, 6], -89588), ([-2, -6], 45997), ([-2, -4], 38051), ([-2, -3], 9637), ([-2, 3], 82279), ([-2, 6], -137913), ([-1, -6], -1709), ([-1, -5], 119066), ([-1, -4], -223175), ([-1, -2], -36341), ([-1, 4], -103737), ([-1, 5], 207846), ([1, -6], -58441), ([1, -5], -154491), ([1, -4], 89588), ([1, -2], 20390), ([1, 2], 36341), ([1, 4], 237324), ([1, 5], -172421), ([1, 6], 1709), ([2, -6], 87590), ([2, -4], 22100), ([2, -3], -135633), ([2, -1], -20390), ([2, 3], 43717), ([2, 4], -38051), ([2, 6], 4326), ([3, -6], 103737), ([3, -5], 20390), ([3, -4], -58441), ([3, -2], -207846), ([3, 2], -119066), ([3, 4], 1709), ([3, 5], 36341), ([3, 6], 223175), ([4, -5], 216179), ([4, -3], 58441), ([4, -2], -22100), ([4, -1], -117381), ([4, 1], -229228), ([4, 5], 130431), ([5, -6], 22100), ([5, -4], 137913), ([5, -3], -20390), ([5, -1], -82279), ([5, 1], -9637), ([5, 4], -45997), ([5, 6], -38051), ([6, -5], -22100), ([6, -3], -103232), ([6, -2], 165856), ([6, -1], 58441), ([6, 2], 180753), ([6, 3], -243377)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor001
