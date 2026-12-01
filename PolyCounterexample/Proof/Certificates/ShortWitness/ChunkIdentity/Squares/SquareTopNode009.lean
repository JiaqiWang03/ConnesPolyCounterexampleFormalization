module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode346
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode377
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode009.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode009.Part001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode009

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareNode346.input ++ SquareNode377.input

def table : RawPoly :=
  tablePart000 ++ tablePart001

theorem table_eq :
    RawPoly.fastMerge SquareNode346.table SquareNode377.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareNode346.eval_table,
    SquareNode377.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares08 ++ squares09 := by
  simp only [input, SquareNode346.input_eq, SquareNode377.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode009
