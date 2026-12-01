module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode060
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode075

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode005

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode060.input ++ ResidualNode075.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode060.table ResidualNode075.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode060.table ResidualNode075.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode060.eval_table,
    ResidualNode075.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses04 ++ residualClasses05 := by
  simp only [input, ResidualNode060.input_eq, ResidualNode075.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode005
