module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf095.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6], -827273), ([-5], 827273), ([-4], 827273), ([-3], -827273), ([-2], -827273), ([-1], 827273), ([1], 827273), ([2], -827273), ([3], -827273), ([4], 827273), ([5], 827273), ([6], -827273), ([-6, -6], 36622), ([-6, -4], 38161), ([-6, -3], 111994), ([-6, -2], 111994), ([-6, 2], 111994), ([-6, 3], 111994), ([-6, 4], 35842), ([-5, -5], -36622), ([-5, -4], -111994), ([-5, -2], -38161), ([-5, -1], -111994), ([-5, 1], -111994), ([-5, 2], -35842), ([-5, 4], -111994), ([-4, -6], -38161), ([-4, -5], -111994), ([-4, -4], -36622), ([-4, -1], -111994), ([-4, 1], -111994), ([-4, 5], -111994), ([-4, 6], -35842), ([-3, -6], 111994), ([-3, -3], 36622), ([-3, -2], 111994), ([-3, -1], 38161), ([-3, 1], 35842), ([-3, 2], 111994), ([-3, 6], 111994), ([-2, -6], 111994), ([-2, -5], 38161), ([-2, -3], 111994), ([-2, -2], 36622), ([-2, 3], 111994), ([-2, 5], 35842), ([-2, 6], 111994), ([-1, -5], -111994), ([-1, -4], -111994), ([-1, -3], -38161), ([-1, -1], -36622), ([-1, 3], -35842), ([-1, 4], -111994), ([-1, 5], -111994), ([1, -5], -111994), ([1, -4], -111994), ([1, -3], -35842), ([1, 1], -36622), ([1, 3], -38161), ([1, 4], -111994), ([1, 5], -111994), ([2, -6], 111994), ([2, -5], 35842), ([2, -3], 111994), ([2, 2], 36622), ([2, 3], 111994), ([2, 5], 38161), ([2, 6], 111994), ([3, -6], 111994), ([3, -2], 111994), ([3, -1], 35842), ([3, 1], 38161), ([3, 2], 111994), ([3, 3], 36622), ([3, 6], 111994), ([4, -6], -35842), ([4, -5], -111994), ([4, -1], -111994), ([4, 1], -111994), ([4, 4], -36622), ([4, 5], -111994), ([4, 6], -38161), ([5, -4], -111994), ([5, -2], -35842), ([5, -1], -111994), ([5, 1], -111994), ([5, 2], -38161), ([5, 4], -111994), ([5, 5], -36622), ([6, -4], 35842), ([6, -3], 111994), ([6, -2], 111994), ([6, 2], 111994), ([6, 3], 111994), ([6, 4], 38161), ([6, 6], 36622)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf095.Factor000
