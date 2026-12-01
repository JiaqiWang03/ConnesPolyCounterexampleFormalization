module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor001

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], -2), ([-6, -3], -99047), ([-6, -2], 266971), ([-6, 2], 99559), ([-6, 3], -267483), ([-5, -6], -63201), ([-5, -4], 269903), ([-5, -1], -105044), ([-5, 1], -272882), ([-5, 4], 108024), ([-4, -5], -283043), ([-4, -1], 118893), ([-4, 1], 247637), ([-4, 5], -83487), ([-3, -6], -54129), ([-3, -5], 28622), ([-3, -4], 21785), ([-3, -2], 70910), ([-3, 2], 235146), ([-3, 6], -251926), ([-2, -6], -285975), ([-2, -4], 22293), ([-2, -3], 124292), ([-2, 3], 253635), ([-2, 6], -91952), ([-1, -6], 28730), ([-1, -5], -51662), ([-1, -4], 73975), ([-1, -2], 20369), ([-1, 4], 232080), ([-1, 5], -254393), ([1, -6], 13363), ([1, -5], 235146), ([1, -4], -251926), ([1, -2], -63771), ([1, 2], 28622), ([1, 4], -54129), ([1, 5], 70910), ([1, 6], 21785), ([2, -6], 108024), ([2, -4], 19800), ([2, -3], -272882), ([2, -1], 14779), ([2, 3], -105044), ([2, 4], -63201), ([2, 6], 269903), ([3, -6], 232080), ([3, -5], 14779), ([3, -4], -63878), ([3, -2], -254393), ([3, 2], -51662), ([3, 4], 28730), ([3, 5], 20369), ([3, 6], 73975), ([4, -5], 99559), ([4, -3], 13363), ([4, -2], 21108), ([4, -1], -267483), ([4, 1], -99047), ([4, 5], 266971), ([5, -6], 21108), ([5, -4], -91952), ([5, -3], -63771), ([5, -1], 253635), ([5, 1], 124292), ([5, 4], -285975), ([5, 6], 22293), ([6, -5], 19800), ([6, -3], 247637), ([6, -2], -83487), ([6, -1], -63878), ([6, 2], -283043), ([6, 3], 118893)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Factor001
