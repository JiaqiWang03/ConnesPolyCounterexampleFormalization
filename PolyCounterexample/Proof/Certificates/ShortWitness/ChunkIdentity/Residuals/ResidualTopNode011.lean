module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode012
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode013

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode011

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode012.input ++ ResidualTopNode013.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode012.table ResidualTopNode013.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode012.table ResidualTopNode013.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode012.eval_table,
    ResidualTopNode013.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses12 ++ residualClasses13 ++ residualClasses14 ++ residualClasses15 := by
  simp only [input, ResidualTopNode012.input_eq, ResidualTopNode013.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode011
