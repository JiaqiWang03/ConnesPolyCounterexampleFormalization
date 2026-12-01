module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], 167579), ([-6, -2], -167579), ([-6, 2], -167579), ([-6, 3], 167579), ([-5, -4], 167579), ([-5, -1], -167579), ([-5, 1], -167579), ([-5, 4], 167579), ([-4, -5], -167579), ([-4, -1], 167579), ([-4, 1], 167579), ([-4, 5], -167579), ([-3, -6], -167579), ([-3, -2], 167579), ([-3, 2], 167579), ([-3, 6], -167579), ([-2, -6], 167579), ([-2, -3], -167579), ([-2, 3], -167579), ([-2, 6], 167579), ([-1, -5], 167579), ([-1, -4], -167579), ([-1, 4], -167579), ([-1, 5], 167579), ([1, -5], 167579), ([1, -4], -167579), ([1, 4], -167579), ([1, 5], 167579), ([2, -6], 167579), ([2, -3], -167579), ([2, 3], -167579), ([2, 6], 167579), ([3, -6], -167579), ([3, -2], 167579), ([3, 2], 167579), ([3, 6], -167579), ([4, -5], -167579), ([4, -1], 167579), ([4, 1], 167579), ([4, 5], -167579), ([5, -4], 167579), ([5, -1], -167579), ([5, 1], -167579), ([5, 4], 167579), ([6, -3], 167579), ([6, -2], -167579), ([6, 2], -167579), ([6, 3], 167579)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor000
