module

public import PolyCounterexample.Proof.Certificates.ShortWitness.FuelMerge
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

/-- Normalize by a balanced merge of singleton polynomials. -/
def RawPoly.fastNormalize (p : RawPoly) : RawPoly :=
  balancedSum 16 (p.map fun t ↦ [t])

theorem RawPoly.eval_fastNormalize (p : RawPoly) : p.fastNormalize.eval = p.eval := by
  rw [fastNormalize, eval_balancedSum]
  simp [eval, List.map_map, Function.comp_def]

/-- Compute a weighted square using balanced normalization. -/
def RawPoly.fastWeightedSquare (q : RawSquare) : RawPoly :=
  scale q.weight (fastNormalize (product (adjointFactor q) (ofFactor q)))

/-- Balanced normalization does not change the evaluation of a weighted square. -/
theorem RawPoly.eval_fastWeightedSquare (q : RawSquare) :
    (fastWeightedSquare q).eval = (weightedSquare q).eval := by
  simp only [fastWeightedSquare, weightedSquare, square, eval_scale, eval_fastNormalize,
    eval_normalize]

end PolyCounterexample.Blueprint.ShortWitness
