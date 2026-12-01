module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode150
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualNode165

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode010

open PolyCounterexample.Blueprint.ShortWitness

def input :=
  ResidualNode150.input ++ ResidualNode165.input

def table : RawPoly :=
  RawPoly.fastMerge ResidualNode150.table ResidualNode165.table

theorem table_eq :
    RawPoly.fastMerge ResidualNode150.table ResidualNode165.table = table := by
  rfl

theorem eval_table : table.eval = (input.map fun c ↦ (RawPoly.ofResidualClass c).eval).sum := by
  rw [← table_eq, RawPoly.eval_fastMerge, ResidualNode150.eval_table,
    ResidualNode165.eval_table]
  simp only [input, List.map_append, List.sum_append]

theorem input_eq : input =
    residualClasses10 ++ residualClasses11 := by
  simp only [input, ResidualNode150.input_eq, ResidualNode165.input_eq,
    List.append_assoc]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.ResidualTopNode010
