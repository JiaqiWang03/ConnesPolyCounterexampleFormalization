module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode408
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode439
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode010.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode010.Part001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode010

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareNode408.input ++ SquareNode439.input

def table : RawPoly :=
  tablePart000 ++ tablePart001

theorem table_eq :
    RawPoly.fastMerge SquareNode408.table SquareNode439.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareNode408.eval_table,
    SquareNode439.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares10 ++ squares11 := by
  simp only [input, SquareNode408.input_eq, SquareNode439.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode010
