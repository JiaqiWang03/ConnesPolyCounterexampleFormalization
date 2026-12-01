module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareTopNode007
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot.Part009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareRoot

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  SquareTopNode000.input ++ SquareTopNode007.input

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007 ++ tablePart008 ++
    tablePart009

theorem table_eq :
    RawPoly.fastMerge SquareTopNode000.table SquareTopNode007.table = table := by
  simp only [SquareTopNode000.table, SquareTopNode001.table,
    SquareTopNode004.table, SquareTopNode007.table,
    SquareTopNode008.table, SquareTopNode011.table,
    RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, SquareTopNode000.eval_table,
    SquareTopNode007.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    squares00 ++ squares01 ++ squares02 ++ squares03 ++
    squares04 ++ squares05 ++ squares06 ++ squares07 ++
    squares08 ++ squares09 ++ squares10 ++ squares11 ++
    squares12 ++ squares13 ++ squares14 ++ squares15 := by
  simp only [input, SquareTopNode000.input_eq, SquareTopNode007.input_eq,
    List.append_assoc]

theorem eval_raw : table.eval = (rawSquares.map RawSquare.semantics).sum := by
  rw [eval_table, input_eq]
  rfl

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareRoot
