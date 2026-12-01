module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode090
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode105

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode006

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode090.input ++ ResidualNode105.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode090.table ResidualNode105.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode090.table ResidualNode105.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode090.eval_table,
    ResidualNode105.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses06 ++ residualClasses07 := by
  simp only [input, ResidualNode090.input_eq, ResidualNode105.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode006
