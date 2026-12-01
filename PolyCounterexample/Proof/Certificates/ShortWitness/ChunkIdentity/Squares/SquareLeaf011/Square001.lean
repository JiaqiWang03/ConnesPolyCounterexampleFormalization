module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square001.Part009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square001

open PolyCounterexample.Blueprint.ShortWitness

def input : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], -2), ([-6, -3], 20468), ([-6, -2], -20869), ([-6, 2], 29049), ([-6, 3], -28648), ([-5, -6], 21743), ([-5, -4], -37919), ([-5, -1], 735), ([-5, 1], 11395), ([-5, 4], 25789), ([-4, -5], -37285), ([-4, -1], 15232), ([-4, 1], -7052), ([-4, 5], 29104), ([-3, -6], 24953), ([-3, -5], -10575), ([-3, -4], 69986), ([-3, -2], -26035), ([-3, 2], 6276), ([-3, 6], -5193), ([-2, -6], -20234), ([-2, -4], 47543), ([-2, -3], -24811), ([-2, 3], 12680), ([-2, 6], 32365), ([-1, -6], -112520), ([-1, -5], 1960), ([-1, -4], 10747), ([-1, -2], 39260), ([-1, 4], -30507), ([-1, 5], 17800), ([1, -6], 59084), ([1, -5], 6276), ([1, -4], -5193), ([1, -2], -118495), ([1, 2], -10575), ([1, 4], 24953), ([1, 5], -26035), ([1, 6], 69986), ([2, -6], 25789), ([2, -4], -100978), ([2, -3], 11395), ([2, -1], 89811), ([2, 3], 735), ([2, 4], 21743), ([2, 6], -37919), ([3, -6], -30507), ([3, -5], 89811), ([3, -4], -16551), ([3, -2], 17800), ([3, 2], 1960), ([3, 4], -112520), ([3, 5], 39260), ([3, 6], 10747), ([4, -5], 29049), ([4, -3], 59084), ([4, -2], 31693), ([4, -1], -28648), ([4, 1], 20468), ([4, 5], -20869), ([5, -6], 31693), ([5, -4], 32365), ([5, -3], -118495), ([5, -1], 12680), ([5, 1], -24811), ([5, 4], -20234), ([5, 6], 47543), ([6, -5], -100978), ([6, -3], -7052), ([6, -2], 29104), ([6, -1], -16551), ([6, 2], -37285), ([6, 3], 15232)] }

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009

theorem table_eq : RawPoly.weightedSquare input = table := by
  simp only [RawPoly.weightedSquare_eq_blockWeightedSquare]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square001
