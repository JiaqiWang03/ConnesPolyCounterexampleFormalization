module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor003

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], 4), ([-6, -3], -322563), ([-6, -2], 207537), ([-6, 2], 235460), ([-6, 3], -120434), ([-5, -6], 7474), ([-5, -4], 67501), ([-5, -1], -36091), ([-5, 1], 137452), ([-5, 4], -168862), ([-4, -5], -186250), ([-4, -1], 317240), ([-4, 1], 125757), ([-4, 5], -256747), ([-3, -6], 307560), ([-3, -5], 47062), ([-3, -4], -55488), ([-3, -2], -166447), ([-3, 2], -238921), ([-3, 6], 97807), ([-2, -6], -46214), ([-2, -4], 46708), ([-2, -3], 59354), ([-2, 3], -160715), ([-2, 6], 147575), ([-1, -6], 41940), ([-1, -5], 189710), ([-1, -4], -312883), ([-1, -2], 12150), ([-1, 4], -92484), ([-1, 5], 215657), ([1, -6], 8935), ([1, -5], -238921), ([1, -4], 97807), ([1, -2], -509), ([1, 2], 47062), ([1, 4], 307560), ([1, 5], -166447), ([1, 6], -55488), ([2, -6], -168862), ([2, -4], 4166), ([2, -3], 137452), ([2, -1], -58703), ([2, 3], -36091), ([2, 4], 7474), ([2, 6], 67501), ([3, -6], -92484), ([3, -5], -58703), ([3, -4], 4613), ([3, -2], 215657), ([3, 2], 189710), ([3, 4], 41940), ([3, 5], 12150), ([3, 6], -312883), ([4, -5], 235460), ([4, -3], 8935), ([4, -2], -58349), ([4, -1], -120434), ([4, 1], -322563), ([4, 5], 207537), ([5, -6], -58349), ([5, -4], 147575), ([5, -3], -509), ([5, -1], -160715), ([5, 1], 59354), ([5, 4], -46214), ([5, 6], 46708), ([6, -5], 4166), ([6, -3], 125757), ([6, -2], -256747), ([6, -1], 4613), ([6, 2], -186250), ([6, 3], 317240)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor003
