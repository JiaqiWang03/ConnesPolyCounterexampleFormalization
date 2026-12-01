module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode012
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode013

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode011

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode012.input ++ SquareTopNode013.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode012.table SquareTopNode013.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode012.table SquareTopNode013.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode012.eval_table,
    SquareTopNode013.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares12 ++ squares13 ++ squares14 ++ squares15 := by
  simp only [input, SquareTopNode012.input_eq, SquareTopNode013.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode011
