module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode004

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode000

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode001.input ++ SquareTopNode004.input

def table : RawPoly :=
  RawPoly.fastMerge SquareTopNode001.table SquareTopNode004.table

theorem table_eq :
    RawPoly.fastMerge SquareTopNode001.table SquareTopNode004.table = table := by
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode001.eval_table,
    SquareTopNode004.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares00 ++ squares01 ++ squares02 ++ squares03 ++
    squares04 ++ squares05 ++ squares06 ++ squares07 := by
  simp only [input, SquareTopNode001.input_eq, SquareTopNode004.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode000
