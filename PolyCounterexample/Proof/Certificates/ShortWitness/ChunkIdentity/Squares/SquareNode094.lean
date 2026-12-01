module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf096
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part009
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part010
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part011
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode094.Part012

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode094

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares00 58 (1 + 1)

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009 ++ tablePart010 ++ tablePart011 ++
    tablePart012

theorem table_eq :
    RawPoly.fastMerge SquareLeaf095.table SquareLeaf096.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareLeaf095.eval_table,
    SquareLeaf096.eval_table]
  have split : input = SquareLeaf095.input ++ SquareLeaf096.input := by
    unfold input SquareLeaf095.input SquareLeaf096.input slice
    rw [List.take_add, List.drop_drop]
  rw [split, List.map_append, List.sum_append]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode094
