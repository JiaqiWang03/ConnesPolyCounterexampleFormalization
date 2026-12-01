module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode006

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode004

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode005.input ++ ResidualTopNode006.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode005.table ResidualTopNode006.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode005.table ResidualTopNode006.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode005.eval_table,
    ResidualTopNode006.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses04 ++ residualClasses05 ++ residualClasses06 ++ residualClasses07 := by
  simp only [input, ResidualTopNode005.input_eq, ResidualTopNode006.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode004
