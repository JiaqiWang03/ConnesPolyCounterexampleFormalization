module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode470
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode501
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode012.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode012.Part001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode012

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareNode470.input ++ SquareNode501.input

def table : RawPoly :=
  tablePart000 ++ tablePart001

theorem table_eq :
    RawPoly.fastMerge SquareNode470.table SquareNode501.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareNode470.eval_table,
    SquareNode501.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares12 ++ squares13 := by
  simp only [input, SquareNode470.input_eq, SquareNode501.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode012
