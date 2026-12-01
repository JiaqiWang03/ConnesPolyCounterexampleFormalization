module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode210
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode225

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode013

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode210.input ++ ResidualNode225.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode210.table ResidualNode225.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode210.table ResidualNode225.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode210.eval_table,
    ResidualNode225.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses14 ++ residualClasses15 := by
  simp only [input, ResidualNode210.input_eq, ResidualNode225.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode013
