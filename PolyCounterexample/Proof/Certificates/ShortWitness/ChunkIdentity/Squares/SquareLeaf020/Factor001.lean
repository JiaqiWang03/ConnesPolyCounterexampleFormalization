module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf020.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -43514), ([-6, -2], -3662), ([-6, 2], 42664), ([-6, 3], 4512), ([-5, -6], 11662), ([-5, -4], 68802), ([-5, -1], 84674), ([-5, 1], -72687), ([-5, 4], -80788), ([-4, -5], -3150), ([-4, -1], 4995), ([-4, 1], -43997), ([-4, 5], 42153), ([-3, -6], -98730), ([-3, -5], 5120), ([-3, -4], -16782), ([-3, -2], -56078), ([-3, 2], 55951), ([-3, 6], 98857), ([-2, -6], 68290), ([-2, -4], 11662), ([-2, -3], -73170), ([-2, 3], 85157), ([-2, 6], -80277), ([-1, -6], -16782), ([-1, -5], 101766), ([-1, -4], -50222), ([-1, -2], 5120), ([-1, 4], 50348), ([-1, 5], -101893), ([1, -6], -16891), ([1, -5], -55951), ([1, -4], -98857), ([1, -2], 5229), ([1, 2], -5120), ([1, 4], 98730), ([1, 5], 56078), ([1, 6], 16782), ([2, -6], 80788), ([2, -4], 22010), ([2, -3], 72687), ([2, -1], -5229), ([2, 3], -84674), ([2, 4], -11662), ([2, 6], -68802), ([3, -6], -50348), ([3, -5], 5229), ([3, -4], -16891), ([3, -2], 101893), ([3, 2], -101766), ([3, 4], 16782), ([3, 5], -5120), ([3, 6], 50222), ([4, -5], -42664), ([4, -3], 16891), ([4, -2], -22010), ([4, -1], -4512), ([4, 1], 43514), ([4, 5], 3662), ([5, -6], 22010), ([5, -4], 80277), ([5, -3], -5229), ([5, -1], -85157), ([5, 1], 73170), ([5, 4], -68290), ([5, 6], -11662), ([6, -5], -22010), ([6, -3], 43997), ([6, -2], -42153), ([6, -1], 16891), ([6, 2], 3150), ([6, 3], -4995)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf020.Factor001
