module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode003

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode001

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode002.input ++ SquareTopNode003.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode002.table SquareTopNode003.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode002.table SquareTopNode003.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode002.eval_table,
    SquareTopNode003.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares00 ++ squares01 ++ squares02 ++ squares03 := by
  simp only [input, SquareTopNode002.input_eq, SquareTopNode003.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode001
