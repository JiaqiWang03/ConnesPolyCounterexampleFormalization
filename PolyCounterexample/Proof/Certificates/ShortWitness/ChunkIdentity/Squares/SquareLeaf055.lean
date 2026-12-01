module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf055.Product000

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares00 32 1

def table : RawPoly := Product000.table

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  have split : input = [Factor000.q] := by
    rfl
  rw [split]
  simp only [List.map_cons, List.map_nil, RawPoly.balancedSum_eq_streamBalancedSum,
    RawPoly.streamBalancedSum, List.foldr, RawPoly.weightedSquare_eq_blockWeightedSquare,
    Product000.table_eq, RawPoly.streamMerge]
  rfl

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055
