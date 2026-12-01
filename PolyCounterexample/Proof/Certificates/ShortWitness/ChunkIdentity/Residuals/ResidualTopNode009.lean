module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode120
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode135

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode009

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode120.input ++ ResidualNode135.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode120.table ResidualNode135.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode120.table ResidualNode135.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode120.eval_table,
    ResidualNode135.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses08 ++ residualClasses09 := by
  simp only [input, ResidualNode120.input_eq, ResidualNode135.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode009
