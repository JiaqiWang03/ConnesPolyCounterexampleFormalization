module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf016.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6], -22299), ([-5], 26412), ([-4], 22299), ([-3], 48711), ([-2], -26412), ([-1], -48711), ([1], -48711), ([2], -26412), ([3], 48711), ([4], 22299), ([5], 26412), ([6], -22299), ([-6, -6], -2405), ([-6, -4], 36771), ([-6, -3], -53219), ([-6, -2], 1484), ([-6, 2], 1484), ([-6, 3], -53219), ([-6, 4], 22751), ([-5, -6], -542), ([-5, -5], 2848), ([-5, -4], 4785), ([-5, -2], -43554), ([-5, -1], 56493), ([-5, 1], 56493), ([-5, 2], -26948), ([-5, 4], 4785), ([-4, -6], -36771), ([-4, -5], -1484), ([-4, -4], 2405), ([-4, -1], 53219), ([-4, 1], 53219), ([-4, 5], -1484), ([-4, 6], -22751), ([-3, -6], 55009), ([-3, -5], -9907), ([-3, -4], -9365), ([-3, -3], 5253), ([-3, -2], 58004), ([-3, -1], -80325), ([-3, 1], -49699), ([-3, 2], 58004), ([-3, 6], 55009), ([-2, -6], -4785), ([-2, -5], 43554), ([-2, -4], 542), ([-2, -3], -56493), ([-2, -2], -2848), ([-2, 3], -56493), ([-2, 5], 26948), ([-2, 6], -4785), ([-1, -6], 9365), ([-1, -5], -58004), ([-1, -4], -55009), ([-1, -3], 80325), ([-1, -2], 9907), ([-1, -1], -5253), ([-1, 3], 49699), ([-1, 4], -55009), ([-1, 5], -58004), ([1, -6], 9365), ([1, -5], -58004), ([1, -4], -55009), ([1, -3], 49699), ([1, -2], 9907), ([1, 1], -5253), ([1, 2], 9907), ([1, 3], 80325), ([1, 4], -55009), ([1, 5], -58004), ([1, 6], 9365), ([2, -6], -4785), ([2, -5], 26948), ([2, -4], 542), ([2, -3], -56493), ([2, -1], 9907), ([2, 2], -2848), ([2, 3], -56493), ([2, 4], 542), ([2, 5], 43554), ([2, 6], -4785), ([3, -6], 55009), ([3, -5], -9907), ([3, -4], -9365), ([3, -2], 58004), ([3, -1], -49699), ([3, 1], -80325), ([3, 2], 58004), ([3, 3], 5253), ([3, 4], -9365), ([3, 5], -9907), ([3, 6], 55009), ([4, -6], -22751), ([4, -5], -1484), ([4, -3], -9365), ([4, -2], 542), ([4, -1], 53219), ([4, 1], 53219), ([4, 4], 2405), ([4, 5], -1484), ([4, 6], -36771), ([5, -6], -542), ([5, -4], 4785), ([5, -3], -9907), ([5, -2], -26948), ([5, -1], 56493), ([5, 1], 56493), ([5, 2], -43554), ([5, 4], 4785), ([5, 5], 2848), ([5, 6], -542), ([6, -5], -542), ([6, -4], 22751), ([6, -3], -53219), ([6, -2], 1484), ([6, -1], 9365), ([6, 2], 1484), ([6, 3], -53219), ([6, 4], 36771), ([6, 6], -2405)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf016.Factor000
