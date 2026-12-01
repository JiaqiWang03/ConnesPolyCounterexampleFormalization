module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode222
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareNode253
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode005.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode005.Part001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode005

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareNode222.input ++ SquareNode253.input

def table : RawPoly :=
  tablePart000 ++ tablePart001

theorem table_eq :
    RawPoly.fastMerge SquareNode222.table SquareNode253.table = table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareNode222.eval_table,
    SquareNode253.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares04 ++ squares05 := by
  simp only [input, SquareNode222.input_eq, SquareNode253.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareTopNode005
