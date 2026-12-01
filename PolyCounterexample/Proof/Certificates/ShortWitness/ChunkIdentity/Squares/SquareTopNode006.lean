module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode284
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode315
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode006.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode006.Part001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode006

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareNode284.input ++ SquareNode315.input

def table : RawPoly :=
  tablePart000 ++ tablePart001

theorem table_eq :
    RawPoly.fastMerge SquareNode284.table SquareNode315.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareNode284.eval_table,
    SquareNode315.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares06 ++ squares07 := by
  simp only [input, SquareNode284.input_eq, SquareNode315.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode006
