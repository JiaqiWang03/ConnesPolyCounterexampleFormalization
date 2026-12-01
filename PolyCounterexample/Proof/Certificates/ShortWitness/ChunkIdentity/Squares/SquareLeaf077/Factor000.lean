module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor000

open PolyCounterexample.Blueprint.ShortWitness

def q : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([-6, -3], -25035), ([-6, -2], 12900), ([-6, 2], -113726), ([-6, 3], 125861), ([-5, -6], 45036), ([-5, -4], -172397), ([-5, -1], 244604), ([-5, 1], 173605), ([-5, 4], -245812), ([-4, -5], 47456), ([-4, -1], 39341), ([-4, 1], 61485), ([-4, 5], -148282), ([-3, -6], 60625), ([-3, -5], -16809), ([-3, -4], -28227), ([-3, -2], -185074), ([-3, 2], -39412), ([-3, 6], 163861), ([-2, -6], -206952), ([-2, -4], 45036), ([-2, -3], 260124), ([-2, 3], 158084), ([-2, 6], -211256), ([-1, -6], -28227), ([-1, -5], -200595), ([-1, -4], 125002), ([-1, -2], -16809), ([-1, 4], 99485), ([-1, 5], -23892), ([1, -6], 10730), ([1, -5], 39412), ([1, -4], -163861), ([1, -2], -55766), ([1, 2], 16809), ([1, 4], -60625), ([1, 5], 185074), ([1, 6], 28227), ([2, -6], 245812), ([2, -4], -27539), ([2, -3], -173605), ([2, -1], 55766), ([2, 3], -244604), ([2, 4], -45036), ([2, 6], 172397), ([3, -6], -99485), ([3, -5], -55766), ([3, -4], 10730), ([3, -2], 23892), ([3, 2], 200595), ([3, 4], 28227), ([3, 5], 16809), ([3, 6], -125002), ([4, -5], 113726), ([4, -3], -10730), ([4, -2], 27539), ([4, -1], -125861), ([4, 1], 25035), ([4, 5], -12900), ([5, -6], -27539), ([5, -4], 211256), ([5, -3], 55766), ([5, -1], -158084), ([5, 1], -260124), ([5, 4], 206952), ([5, 6], -45036), ([6, -5], 27539), ([6, -3], -61485), ([6, -2], 148282), ([6, -1], -10730), ([6, 2], -47456), ([6, 3], -39341)] }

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

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf077.Factor000
