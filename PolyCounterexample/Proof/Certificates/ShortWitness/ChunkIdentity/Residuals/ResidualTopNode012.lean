module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode180
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode195

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode012

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode180.input ++ ResidualNode195.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode180.table ResidualNode195.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode180.table ResidualNode195.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode180.eval_table,
    ResidualNode195.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses12 ++ residualClasses13 := by
  simp only [input, ResidualNode180.input_eq, ResidualNode195.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode012
