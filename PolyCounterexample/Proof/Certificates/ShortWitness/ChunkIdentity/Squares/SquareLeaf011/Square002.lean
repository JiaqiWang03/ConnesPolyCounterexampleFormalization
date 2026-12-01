module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square002.Part009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square002

open PolyCounterexample.Blueprint.ShortWitness

def input : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], 2), ([-6, -3], -33070), ([-6, -2], -4233), ([-6, 2], 20506), ([-6, 3], 16797), ([-5, -6], 119191), ([-5, -4], -2842), ([-5, -1], -31462), ([-5, 1], 13533), ([-5, 4], 20771), ([-4, -5], -8333), ([-4, -1], -19696), ([-4, 1], 35969), ([-4, 5], -7940), ([-3, -6], -29773), ([-3, -5], -43971), ([-3, -4], 98527), ([-3, -2], -19995), ([-3, 2], 15725), ([-3, 6], 34042), ([-2, -6], -9723), ([-2, -4], -104221), ([-2, -3], -16431), ([-2, 3], 34360), ([-2, 6], -8206), ([-1, -6], -35659), ([-1, -5], -27898), ([-1, -4], -22994), ([-1, -2], 101032), ([-1, 4], 18724), ([-1, 5], 32168), ([1, -6], -70638), ([1, -5], 15725), ([1, -4], 34042), ([1, -2], 16083), ([1, 2], -43971), ([1, 4], -29773), ([1, 5], -19995), ([1, 6], 98527), ([2, -6], 20771), ([2, -4], -2077), ([2, -3], 13533), ([2, -1], -73144), ([2, 3], -31462), ([2, 4], 119191), ([2, 6], -2842), ([3, -6], 18724), ([3, -5], -73144), ([3, -4], 7771), ([3, -2], 32168), ([3, 2], -27898), ([3, 4], -35659), ([3, 5], 101032), ([3, 6], -22994), ([4, -5], 20506), ([4, -3], -70638), ([4, -2], -12894), ([4, -1], 16797), ([4, 1], -33070), ([4, 5], -4233), ([5, -6], -12894), ([5, -4], -8206), ([5, -3], 16083), ([5, -1], 34360), ([5, 1], -16431), ([5, 4], -9723), ([5, 6], -104221), ([6, -5], -2077), ([6, -3], 35969), ([6, -2], -7940), ([6, -1], 7771), ([6, 2], -8333), ([6, 3], -19696)] }

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009

theorem table_eq : RawPoly.weightedSquare input = table := by
  simp only [RawPoly.weightedSquare_eq_blockWeightedSquare]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square002
