module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode030
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode045

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode003

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode030.input ++ ResidualNode045.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode030.table ResidualNode045.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode030.table ResidualNode045.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode030.eval_table,
    ResidualNode045.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses02 ++ residualClasses03 := by
  simp only [input, ResidualNode030.input_eq, ResidualNode045.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode003
