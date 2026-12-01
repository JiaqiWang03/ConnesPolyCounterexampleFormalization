module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf085.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -220899), ([-6, -2], 220899), ([-6, 2], 220899), ([-6, 3], -220899), ([-5, -6], -173447), ([-5, -4], 220899), ([-5, -1], -220899), ([-5, 1], -220899), ([-5, 4], 220899), ([-4, -5], -220899), ([-4, -1], 220899), ([-4, 1], 220899), ([-4, 5], -220899), ([-3, -6], 220899), ([-3, -5], 173447), ([-3, -4], -173447), ([-3, -2], -220899), ([-3, 2], -220899), ([-3, 6], 220899), ([-2, -6], -220899), ([-2, -4], 173447), ([-2, -3], 220899), ([-2, 3], 220899), ([-2, 6], -220899), ([-1, -6], 173447), ([-1, -5], 220899), ([-1, -4], -220899), ([-1, -2], -173447), ([-1, 4], -220899), ([-1, 5], 220899), ([1, -6], 173447), ([1, -5], 220899), ([1, -4], -220899), ([1, -2], -173447), ([1, 2], -173447), ([1, 4], -220899), ([1, 5], 220899), ([1, 6], 173447), ([2, -6], -220899), ([2, -4], 173447), ([2, -3], 220899), ([2, -1], -173447), ([2, 3], 220899), ([2, 4], 173447), ([2, 6], -220899), ([3, -6], 220899), ([3, -5], 173447), ([3, -4], -173447), ([3, -2], -220899), ([3, 2], -220899), ([3, 4], -173447), ([3, 5], 173447), ([3, 6], 220899), ([4, -5], -220899), ([4, -3], -173447), ([4, -2], 173447), ([4, -1], 220899), ([4, 1], 220899), ([4, 5], -220899), ([5, -6], -173447), ([5, -4], 220899), ([5, -3], 173447), ([5, -1], -220899), ([5, 1], -220899), ([5, 4], 220899), ([5, 6], -173447), ([6, -5], -173447), ([6, -3], -220899), ([6, -2], 220899), ([6, -1], 173447), ([6, 2], 220899), ([6, 3], -220899)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf085.Factor001
