module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Factor001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Product001.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Product001.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Product001.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Product001.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf030.Product001.Part004

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Product001

open PolyCounterexample.Blueprint.ShortWitness

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004

theorem table_eq : RawPoly.blockWeightedSquare Factor001.q = table := by
  simp only [RawPoly.blockWeightedSquare]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf030.Product001
