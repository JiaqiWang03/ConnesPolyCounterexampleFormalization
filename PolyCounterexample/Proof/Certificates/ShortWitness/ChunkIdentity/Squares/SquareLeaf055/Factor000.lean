module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6], -23022), ([-5], 23022), ([-4], 23022), ([-3], -23022), ([-2], -23022), ([-1], 23022), ([1], 23022), ([2], -23022), ([3], -23022), ([4], 23022), ([5], 23022), ([6], -23022), ([-6, -6], 166928), ([-6, -4], 45219), ([-6, -3], -63676), ([-6, -2], -63676), ([-6, 2], -63676), ([-6, 3], -63676), ([-6, 4], 45779), ([-5, -5], -166928), ([-5, -4], 63676), ([-5, -2], -45219), ([-5, -1], 63676), ([-5, 1], 63676), ([-5, 2], -45779), ([-5, 4], 63676), ([-4, -6], -45219), ([-4, -5], 63676), ([-4, -4], -166928), ([-4, -1], 63676), ([-4, 1], 63676), ([-4, 5], 63676), ([-4, 6], -45779), ([-3, -6], -63676), ([-3, -3], 166928), ([-3, -2], -63676), ([-3, -1], 45219), ([-3, 1], 45779), ([-3, 2], -63676), ([-3, 6], -63676), ([-2, -6], -63676), ([-2, -5], 45219), ([-2, -3], -63676), ([-2, -2], 166928), ([-2, 3], -63676), ([-2, 5], 45779), ([-2, 6], -63676), ([-1, -5], 63676), ([-1, -4], 63676), ([-1, -3], -45219), ([-1, -1], -166928), ([-1, 3], -45779), ([-1, 4], 63676), ([-1, 5], 63676), ([1, -5], 63676), ([1, -4], 63676), ([1, -3], -45779), ([1, 1], -166928), ([1, 3], -45219), ([1, 4], 63676), ([1, 5], 63676), ([2, -6], -63676), ([2, -5], 45779), ([2, -3], -63676), ([2, 2], 166928), ([2, 3], -63676), ([2, 5], 45219), ([2, 6], -63676), ([3, -6], -63676), ([3, -2], -63676), ([3, -1], 45779), ([3, 1], 45219), ([3, 2], -63676), ([3, 3], 166928), ([3, 6], -63676), ([4, -6], -45779), ([4, -5], 63676), ([4, -1], 63676), ([4, 1], 63676), ([4, 4], -166928), ([4, 5], 63676), ([4, 6], -45219), ([5, -4], 63676), ([5, -2], -45779), ([5, -1], 63676), ([5, 1], 63676), ([5, 2], -45219), ([5, 4], 63676), ([5, 5], -166928), ([6, -4], 45779), ([6, -3], -63676), ([6, -2], -63676), ([6, 2], -63676), ([6, 3], -63676), ([6, 4], 45219), ([6, 6], 166928)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055.Factor000
