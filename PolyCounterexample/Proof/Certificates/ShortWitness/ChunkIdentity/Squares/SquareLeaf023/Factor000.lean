module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -49681), ([-6, -2], -99494), ([-6, 2], 87902), ([-6, 3], 61272), ([-5, -6], -21237), ([-5, -4], -19126), ([-5, -1], -25271), ([-5, 1], 62876), ([-5, 4], -18479), ([-4, -5], -55834), ([-4, -1], 102507), ([-4, 1], -90916), ([-4, 5], 44243), ([-3, -6], -48547), ([-3, -5], 11576), ([-3, -4], 9661), ([-3, -2], 89930), ([-3, 2], -100718), ([-3, 6], 59335), ([-2, -6], -62786), ([-2, -4], -21237), ([-2, -3], 21641), ([-2, 3], 15964), ([-2, 6], 25181), ([-1, -6], 9661), ([-1, -5], 43018), ([-1, -4], 103642), ([-1, -2], 11576), ([-1, 4], -92853), ([-1, 5], -53806), ([1, -6], 347), ([1, -5], 100718), ([1, -4], -59335), ([1, -2], 20890), ([1, 2], -11576), ([1, 4], 48547), ([1, 5], -89930), ([1, 6], -9661), ([2, -6], 18479), ([2, -4], 11229), ([2, -3], -62876), ([2, -1], -20890), ([2, 3], 25271), ([2, 4], 21237), ([2, 6], 19126), ([3, -6], 92853), ([3, -5], 20890), ([3, -4], 347), ([3, -2], 53806), ([3, 2], -43018), ([3, 4], -9661), ([3, 5], -11576), ([3, 6], -103642), ([4, -5], -87902), ([4, -3], -347), ([4, -2], -11229), ([4, -1], -61272), ([4, 1], 49681), ([4, 5], 99494), ([5, -6], 11229), ([5, -4], -25181), ([5, -3], -20890), ([5, -1], -15964), ([5, 1], -21641), ([5, 4], 62786), ([5, 6], 21237), ([6, -5], -11229), ([6, -3], 90916), ([6, -2], -44243), ([6, -1], -347), ([6, 2], 55834), ([6, 3], -102507)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf023.Factor000
