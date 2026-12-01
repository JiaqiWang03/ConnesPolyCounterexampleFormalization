module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf011.Square000.Part009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square000

open PolyCounterexample.Blueprint.ShortWitness

def input : RawSquare :=
    { weight := ((1 : ℚ) / 576000000000000), terms := [([], -2), ([-6, -3], -4146), ([-6, -2], -32808), ([-6, 2], 16292), ([-6, 3], 20662), ([-5, -6], 8669), ([-5, -4], -9157), ([-5, -1], 23225), ([-5, 1], -34882), ([-5, 4], 20815), ([-4, -5], -8377), ([-4, -1], -30163), ([-4, 1], 13648), ([-4, 5], 24893), ([-3, -6], -4551), ([-3, -5], -112735), ([-3, -4], 12203), ([-3, -2], 21264), ([-3, 2], -35257), ([-3, 6], 18545), ([-2, -6], -32028), ([-2, -4], 40400), ([-2, -3], 25381), ([-2, 3], -13724), ([-2, 6], 20370), ([-1, -6], 28674), ([-1, -5], 27343), ([-1, -4], -29758), ([-1, -2], 54824), ([-1, 4], 15764), ([-1, 5], -13349), ([1, -6], 79207), ([1, -5], -35257), ([1, -4], 18545), ([1, -2], 21325), ([1, 2], -112735), ([1, 4], -4551), ([1, 5], 21264), ([1, 6], 12203), ([2, -6], 20815), ([2, -4], 67480), ([2, -3], -34882), ([2, -1], 36586), ([2, 3], 23225), ([2, 4], 8669), ([2, 6], -9157), ([3, -6], 15764), ([3, -5], 36586), ([3, -4], -120084), ([3, -2], -13349), ([3, 2], 27343), ([3, 4], 28674), ([3, 5], 54824), ([3, 6], -29758), ([4, -5], 16292), ([4, -3], 79207), ([4, -2], -116550), ([4, -1], 20662), ([4, 1], -4146), ([4, 5], -32808), ([5, -6], -116550), ([5, -4], 20370), ([5, -3], 21325), ([5, -1], -13724), ([5, 1], 25381), ([5, 4], -32028), ([5, 6], 40400), ([6, -5], 67480), ([6, -3], 13648), ([6, -2], 24893), ([6, -1], -120084), ([6, 2], -8377), ([6, 3], -30163)] }

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009

theorem table_eq : RawPoly.weightedSquare input = table := by
  simp only [RawPoly.weightedSquare_eq_blockWeightedSquare]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf011.Square000
