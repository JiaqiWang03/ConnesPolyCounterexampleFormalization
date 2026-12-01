module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode011

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode007

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode008.input ++ SquareTopNode011.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode008.table SquareTopNode011.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode008.table SquareTopNode011.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode008.eval_table,
    SquareTopNode011.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares08 ++ squares09 ++ squares10 ++ squares11 ++
    squares12 ++ squares13 ++ squares14 ++ squares15 := by
  simp only [input, SquareTopNode008.input_eq, SquareTopNode011.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode007
