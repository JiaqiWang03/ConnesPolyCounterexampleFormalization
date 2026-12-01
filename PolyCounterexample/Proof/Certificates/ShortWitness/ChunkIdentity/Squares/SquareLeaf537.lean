module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf537

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 12 13

def table : RawPoly :=
  [
    ([], ((903163 : ℚ) / 57600000000000)),
    ([-6, -1, -5, 2], ((-12617 : ℚ) / 48000000000000)),
    ([-6, 2, -5, 4], ((-256099 : ℚ) / 576000000000000)),
    ([-5, 4, -5, 4], ((-7277 : ℚ) / 16000000000000)),
    ([-4, -1, -5, 2], ((-69389 : ℚ) / 144000000000000)),
    ([-4, 5, -4, -1], ((-238009 : ℚ) / 192000000000000)),
    ([-4, 5, -4, 1], ((-715757 : ℚ) / 576000000000000)),
    ([-4, 5, -4, 5], ((-7277 : ℚ) / 16000000000000)),
    ([-4, 5, -2, 6], ((-256099 : ℚ) / 576000000000000)),
    ([-4, 5, -1, 3], ((-429539 : ℚ) / 576000000000000)),
    ([-4, 5, 2, -6], ((-100001 : ℚ) / 64000000000000)),
    ([-4, 5, 2, 2], ((-1483 : ℚ) / 4500000000000)),
    ([-4, 5, 5, -2], ((-24723 : ℚ) / 64000000000000)),
    ([-4, 5, 6, -4], ((-6019 : ℚ) / 64000000000000)),
    ([-3, 1, -5, 4], ((-429539 : ℚ) / 576000000000000)),
    ([-2, -2, -5, 4], ((-1483 : ℚ) / 4500000000000)),
    ([-2, 5, 1, -4], ((-256099 : ℚ) / 576000000000000)),
    ([-2, 5, 1, 4], ((-69389 : ℚ) / 144000000000000)),
    ([-2, 5, 1, 6], ((-12617 : ℚ) / 48000000000000)),
    ([-2, 5, 5, -4], ((-86851 : ℚ) / 576000000000000)),
    ([-1, 4, -5, 4], ((-715757 : ℚ) / 576000000000000)),
    ([1, 4, -5, 4], ((-238009 : ℚ) / 192000000000000)),
    ([2, -5, -5, 4], ((-24723 : ℚ) / 64000000000000)),
    ([4, -6, -5, 4], ((-6019 : ℚ) / 64000000000000)),
    ([4, -5, -5, 2], ((-86851 : ℚ) / 576000000000000)),
    ([4, -1, -5, 2], ((-256099 : ℚ) / 576000000000000)),
    ([6, -2, -5, 4], ((-100001 : ℚ) / 64000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf537
