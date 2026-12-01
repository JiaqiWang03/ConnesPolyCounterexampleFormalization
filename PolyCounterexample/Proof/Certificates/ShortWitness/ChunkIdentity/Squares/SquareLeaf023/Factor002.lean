module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor002

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -37175), ([-6, -2], 37175), ([-6, 2], 37175), ([-6, 3], -37175), ([-5, -6], 94692), ([-5, -4], 37175), ([-5, -1], -37175), ([-5, 1], -37175), ([-5, 4], 37175), ([-4, -5], -37175), ([-4, -1], 37175), ([-4, 1], 37175), ([-4, 5], -37175), ([-3, -6], 37175), ([-3, -5], -94692), ([-3, -4], 94692), ([-3, -2], -37175), ([-3, 2], -37175), ([-3, 6], 37175), ([-2, -6], -37175), ([-2, -4], -94692), ([-2, -3], 37175), ([-2, 3], 37175), ([-2, 6], -37175), ([-1, -6], -94692), ([-1, -5], 37175), ([-1, -4], -37175), ([-1, -2], 94692), ([-1, 4], -37175), ([-1, 5], 37175), ([1, -6], -94692), ([1, -5], 37175), ([1, -4], -37175), ([1, -2], 94692), ([1, 2], 94692), ([1, 4], -37175), ([1, 5], 37175), ([1, 6], -94692), ([2, -6], -37175), ([2, -4], -94692), ([2, -3], 37175), ([2, -1], 94692), ([2, 3], 37175), ([2, 4], -94692), ([2, 6], -37175), ([3, -6], 37175), ([3, -5], -94692), ([3, -4], 94692), ([3, -2], -37175), ([3, 2], -37175), ([3, 4], 94692), ([3, 5], -94692), ([3, 6], 37175), ([4, -5], -37175), ([4, -3], 94692), ([4, -2], -94692), ([4, -1], 37175), ([4, 1], 37175), ([4, 5], -37175), ([5, -6], 94692), ([5, -4], 37175), ([5, -3], -94692), ([5, -1], -37175), ([5, 1], -37175), ([5, 4], 37175), ([5, 6], 94692), ([6, -5], 94692), ([6, -3], -37175), ([6, -2], 37175), ([6, -1], -94692), ([6, 2], 37175), ([6, 3], -37175)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor002
