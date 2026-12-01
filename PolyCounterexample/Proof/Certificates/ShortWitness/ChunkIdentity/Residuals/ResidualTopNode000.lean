module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode004

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode000

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode001.input ++ ResidualTopNode004.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode001.table ResidualTopNode004.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode001.table ResidualTopNode004.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode001.eval_table,
    ResidualTopNode004.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses00 ++ residualClasses01 ++ residualClasses02 ++ residualClasses03 ++
    residualClasses04 ++ residualClasses05 ++ residualClasses06 ++ residualClasses07 := by
  simp only [input, ResidualTopNode001.input_eq, ResidualTopNode004.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode000
