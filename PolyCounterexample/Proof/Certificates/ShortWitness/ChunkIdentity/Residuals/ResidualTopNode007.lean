module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode011

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode007

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode008.input ++ ResidualTopNode011.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode008.table ResidualTopNode011.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode008.table ResidualTopNode011.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode008.eval_table,
    ResidualTopNode011.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses08 ++ residualClasses09 ++ residualClasses10 ++ residualClasses11 ++
    residualClasses12 ++ residualClasses13 ++ residualClasses14 ++ residualClasses15 := by
  simp only [input, ResidualTopNode008.input_eq, ResidualTopNode011.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode007
