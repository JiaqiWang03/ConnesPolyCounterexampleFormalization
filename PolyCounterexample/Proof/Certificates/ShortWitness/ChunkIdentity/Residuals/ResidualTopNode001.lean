module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualTopNode003

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode001

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualTopNode002.input ++ ResidualTopNode003.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualTopNode002.table ResidualTopNode003.table

theorem table_eq :
    RawPoly.fastMerge ResidualTopNode002.table ResidualTopNode003.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualTopNode002.eval_table,
    ResidualTopNode003.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses00 ++ residualClasses01 ++ residualClasses02 ++ residualClasses03 := by
  simp only [input, ResidualTopNode002.input_eq, ResidualTopNode003.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode001
