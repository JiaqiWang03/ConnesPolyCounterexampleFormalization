module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode015

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode002

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode000.input ++ ResidualNode015.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode000.table ResidualNode015.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode000.table ResidualNode015.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode000.eval_table,
    ResidualNode015.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses00 ++ residualClasses01 := by
  simp only [input, ResidualNode000.input_eq, ResidualNode015.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode002
