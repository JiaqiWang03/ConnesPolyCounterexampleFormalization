module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], 2), ([-6, -3], 16195), ([-6, -2], 113208), ([-6, 2], -132545), ([-6, 3], 3142), ([-5, -6], -56590), ([-5, -4], 52795), ([-5, -1], 75888), ([-5, 1], -16008), ([-5, 4], -112676), ([-4, -5], 13973), ([-4, -1], -132643), ([-4, 1], 113305), ([-4, 5], 5364), ([-3, -6], -6379), ([-3, -5], 6011), ([-3, -4], 42009), ([-3, -2], -110788), ([-3, 2], 45388), ([-3, 6], 71779), ([-2, -6], 74386), ([-2, -4], 2102), ([-2, -3], -113492), ([-2, 3], 53612), ([-2, 6], -14505), ([-1, -6], 7881), ([-1, -5], 73184), ([-1, -4], -110069), ([-1, -2], 10100), ([-1, 4], 44669), ([-1, 5], -7784), ([1, -6], 6445), ([1, -5], 45388), ([1, -4], 71779), ([1, -2], -54465), ([1, 2], 6011), ([1, 4], -6379), ([1, 5], -110788), ([1, 6], 42009), ([2, -6], -112676), ([2, -4], 12225), ([2, -3], -16008), ([2, -1], 38354), ([2, 3], 75888), ([2, 4], -56590), ([2, 6], 52795), ([3, -6], 44669), ([3, -5], 38354), ([3, -4], -56335), ([3, -2], -7784), ([3, 2], 73184), ([3, 4], 7881), ([3, 5], 10100), ([3, 6], -110069), ([4, -5], -132545), ([4, -3], 6445), ([4, -2], 42263), ([4, -1], 3142), ([4, 1], 16195), ([4, 5], 113208), ([5, -6], 42263), ([5, -4], -14505), ([5, -3], -54465), ([5, -1], 53612), ([5, 1], -113492), ([5, 4], 74386), ([5, 6], 2102), ([6, -5], 12225), ([6, -3], 113305), ([6, -2], 5364), ([6, -1], -56335), ([6, 2], 13973), ([6, 3], -132643)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Factor001
