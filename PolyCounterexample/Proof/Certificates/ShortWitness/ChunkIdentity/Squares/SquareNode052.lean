module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode054
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part009
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part010
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part011
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode052.Part012

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode052

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares00 31 (1 + 2)

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009 ++ tablePart010 ++ tablePart011 ++
    tablePart012

theorem table_eq :
    RawPoly.fastMerge SquareLeaf053.table SquareNode054.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareLeaf053.eval_table,
    SquareNode054.eval_table]
  have split : input = SquareLeaf053.input ++ SquareNode054.input := by
    unfold input SquareLeaf053.input SquareNode054.input slice
    rw [List.take_add, List.drop_drop]
  rw [split, List.map_append, List.sum_append]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode052
