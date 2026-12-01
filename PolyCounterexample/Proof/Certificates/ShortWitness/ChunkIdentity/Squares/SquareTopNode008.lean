module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode009
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode010

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode008

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode009.input ++ SquareTopNode010.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode009.table SquareTopNode010.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode009.table SquareTopNode010.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode009.eval_table,
    SquareTopNode010.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares08 ++ squares09 ++ squares10 ++ squares11 := by
  simp only [input, SquareTopNode009.input_eq, SquareTopNode010.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode008
