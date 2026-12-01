module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor002

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], 31019), ([-6, -2], 21780), ([-6, 2], -222409), ([-6, 3], 169610), ([-5, -6], 7177), ([-5, -4], 193431), ([-5, -1], -320129), ([-5, 1], -146498), ([-5, 4], 273196), ([-4, -5], -4139), ([-4, -1], -6515), ([-4, 1], -194114), ([-4, 5], 204768), ([-3, -6], 131515), ([-3, -5], 32675), ([-3, -4], 23416), ([-3, -2], -286508), ([-3, 2], -49424), ([-3, 6], 204417), ([-2, -6], -175790), ([-2, -4], 37725), ([-2, -3], 309593), ([-2, 3], 157033), ([-2, 6], -290837), ([-1, -6], 38954), ([-1, -5], 275972), ([-1, -4], -107011), ([-1, -2], -59492), ([-1, 4], -228921), ([-1, 5], 59960), ([1, -6], -61995), ([1, -5], -49424), ([1, -4], 204417), ([1, -2], 5904), ([1, 2], 32675), ([1, 4], 131515), ([1, 5], -286508), ([1, 6], 23416), ([2, -6], 273196), ([2, -4], -60765), ([2, -3], -146498), ([2, -1], 20913), ([2, 3], -320129), ([2, 4], 7177), ([2, 6], 193431), ([3, -6], -228921), ([3, -5], 20913), ([3, -4], -375), ([3, -2], 59960), ([3, 2], 275972), ([3, 4], 38954), ([3, 5], -59492), ([3, 6], -107011), ([4, -5], -222409), ([4, -3], -61995), ([4, -2], 15864), ([4, -1], 169610), ([4, 1], 31019), ([4, 5], 21780), ([5, -6], 15864), ([5, -4], -290837), ([5, -3], 5904), ([5, -1], 157033), ([5, 1], 309593), ([5, 4], -175790), ([5, 6], 37725), ([6, -5], -60765), ([6, -3], -194114), ([6, -2], 204768), ([6, -1], -375), ([6, 2], -4139), ([6, 3], -6515)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor002
