module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf020.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], -2), ([-6], -398), ([-5], 143), ([-4], 398), ([-3], -466), ([-2], -143), ([-1], 466), ([1], -466), ([2], 143), ([3], 466), ([4], -398), ([5], -143), ([6], 398), ([-6, -6], -7684), ([-6, -4], 17057), ([-6, -3], 12205), ([-6, -2], 1557), ([-6, 2], 76614), ([-6, 3], 65966), ([-6, 4], 25021), ([-5, -6], -22429), ([-5, -5], 2761), ([-5, -4], 42647), ([-5, -2], -6129), ([-5, -1], -1792), ([-5, 1], -26298), ([-5, 2], -8991), ([-5, 4], -70737), ([-4, -6], -17057), ([-4, -5], -55117), ([-4, -4], 7684), ([-4, -1], 4203), ([-4, 1], -82374), ([-4, 5], -23055), ([-4, 6], -25021), ([-3, -6], 7728), ([-3, -5], -28483), ([-3, -4], -6054), ([-3, -3], -9013), ([-3, -2], 57927), ([-3, -1], 20006), ([-3, 1], 29348), ([-3, 2], 33762), ([-3, 6], 83961), ([-2, -6], 10912), ([-2, -5], 6129), ([-2, -4], 22429), ([-2, -3], -43871), ([-2, -2], -2761), ([-2, 3], 71961), ([-2, 5], 8991), ([-2, 6], 17178), ([-1, -6], 6054), ([-1, -5], -12264), ([-1, -4], -24136), ([-1, -3], -20006), ([-1, -2], 28483), ([-1, -1], 9013), ([-1, 3], -29348), ([-1, 4], -67552), ([-1, 5], -79424), ([1, -6], -76072), ([1, -5], 33762), ([1, -4], 83961), ([1, -3], 29348), ([1, -2], -53643), ([1, 1], -9013), ([1, 2], -28483), ([1, 3], 20006), ([1, 4], 7728), ([1, 5], 57927), ([1, 6], -6054), ([2, -6], -70737), ([2, -5], -8991), ([2, -4], 47589), ([2, -3], -26298), ([2, -1], 53643), ([2, 2], 2761), ([2, 3], -1792), ([2, 4], -22429), ([2, 5], -6129), ([2, 6], 42647), ([3, -6], -67552), ([3, -5], 53643), ([3, -4], 76072), ([3, -2], -79424), ([3, -1], -29348), ([3, 1], -20006), ([3, 2], -12264), ([3, 3], 9013), ([3, 4], 6054), ([3, 5], 28483), ([3, 6], -24136), ([4, -6], 25021), ([4, -5], 76614), ([4, -3], -76072), ([4, -2], -47589), ([4, -1], 65966), ([4, 1], 12205), ([4, 4], -7684), ([4, 5], 1557), ([4, 6], 17057), ([5, -6], -47589), ([5, -4], 17178), ([5, -3], -53643), ([5, -2], 8991), ([5, -1], 71961), ([5, 1], -43871), ([5, 2], 6129), ([5, 4], 10912), ([5, 5], -2761), ([5, 6], 22429), ([6, -5], 47589), ([6, -4], -25021), ([6, -3], -82374), ([6, -2], -23055), ([6, -1], 76072), ([6, 2], -55117), ([6, 3], 4203), ([6, 4], -17057), ([6, 6], 7684)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf020.Factor000
