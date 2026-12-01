module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode006

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode004

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode005.input ++ SquareTopNode006.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode005.table SquareTopNode006.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode005.table SquareTopNode006.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode005.eval_table,
    SquareTopNode006.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares04 ++ squares05 ++ squares06 ++ squares07 := by
  simp only [input, SquareTopNode005.input_eq, SquareTopNode006.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode004
