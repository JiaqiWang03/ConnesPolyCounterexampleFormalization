module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode009
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode010

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode008

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode009.input ++ ResidualTopNode010.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode009.table ResidualTopNode010.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode009.table ResidualTopNode010.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode009.eval_table,
    ResidualTopNode010.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses08 ++ residualClasses09 ++ residualClasses10 ++ residualClasses11 := by
  simp only [input, ResidualTopNode009.input_eq, ResidualTopNode010.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode008
