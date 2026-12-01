module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf028.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6], -29284), ([-5], 29284), ([-4], 29284), ([-3], -29284), ([-2], -29284), ([-1], 29284), ([1], 29284), ([2], -29284), ([3], -29284), ([4], 29284), ([5], 29284), ([6], -29284), ([-6, -6], -102479), ([-6, -4], 50388), ([-6, -3], -51711), ([-6, -2], -51711), ([-6, 2], -51711), ([-6, 3], -51711), ([-6, 4], 21471), ([-5, -5], 102479), ([-5, -4], 51711), ([-5, -2], -50388), ([-5, -1], 51711), ([-5, 1], 51711), ([-5, 2], -21471), ([-5, 4], 51711), ([-4, -6], -50388), ([-4, -5], 51711), ([-4, -4], 102479), ([-4, -1], 51711), ([-4, 1], 51711), ([-4, 5], 51711), ([-4, 6], -21471), ([-3, -6], -51711), ([-3, -3], -102479), ([-3, -2], -51711), ([-3, -1], 50388), ([-3, 1], 21471), ([-3, 2], -51711), ([-3, 6], -51711), ([-2, -6], -51711), ([-2, -5], 50388), ([-2, -3], -51711), ([-2, -2], -102479), ([-2, 3], -51711), ([-2, 5], 21471), ([-2, 6], -51711), ([-1, -5], 51711), ([-1, -4], 51711), ([-1, -3], -50388), ([-1, -1], 102479), ([-1, 3], -21471), ([-1, 4], 51711), ([-1, 5], 51711), ([1, -5], 51711), ([1, -4], 51711), ([1, -3], -21471), ([1, 1], 102479), ([1, 3], -50388), ([1, 4], 51711), ([1, 5], 51711), ([2, -6], -51711), ([2, -5], 21471), ([2, -3], -51711), ([2, 2], -102479), ([2, 3], -51711), ([2, 5], 50388), ([2, 6], -51711), ([3, -6], -51711), ([3, -2], -51711), ([3, -1], 21471), ([3, 1], 50388), ([3, 2], -51711), ([3, 3], -102479), ([3, 6], -51711), ([4, -6], -21471), ([4, -5], 51711), ([4, -1], 51711), ([4, 1], 51711), ([4, 4], 102479), ([4, 5], 51711), ([4, 6], -50388), ([5, -4], 51711), ([5, -2], -21471), ([5, -1], 51711), ([5, 1], 51711), ([5, 2], -50388), ([5, 4], 51711), ([5, 5], 102479), ([6, -4], 21471), ([6, -3], -51711), ([6, -2], -51711), ([6, 2], -51711), ([6, 3], -51711), ([6, 4], 50388), ([6, 6], -102479)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf028.Factor000
