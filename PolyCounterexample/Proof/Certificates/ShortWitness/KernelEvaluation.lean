module

public import PolyCounterexample.Proof.Certificates.ShortWitness.FastSquare
public import PolyCounterexample.Proof.Certificates.ShortWitness.ArithmeticResidual
public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualSemantics

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

theorem RawPoly.eval_flatMap (cs : List RawResidualClass) :
    RawPoly.eval (cs.flatMap ofResidualClass) = (cs.map fun c ↦ (ofResidualClass c).eval).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, RawPoly.eval_append, ih]

theorem eval_sortedBase :
    (RawPoly.fastMerge (RawPoly.scale (1 / 576) rawDeltaSquared)
      (RawPoly.scale (-1 / 3456) rawDelta.normalize)).eval = rawBase.eval := by
  simp only [RawPoly.eval_fastMerge, rawBase, RawPoly.eval_merge, RawPoly.eval_scale,
    RawPoly.eval_normalize]

theorem eval_sortedSquares :
    (RawPoly.balancedSum 12 (rawSquares.map RawPoly.fastWeightedSquare)).eval = rawSquaresPolynomial.eval := by
  rw [RawPoly.eval_balancedSum, rawSquaresPolynomial, RawPoly.eval_mergeAll]
  simp only [List.map_map, Function.comp_def, RawPoly.eval_fastWeightedSquare]

/-- Evaluation of the balanced residual table gives the residual ring element. -/
theorem eval_sortedTable :
    (RawPoly.balancedSum 12 (rawResidualClasses.map fun c ↦ (RawPoly.ofResidualClass c).normalize)).eval =
      rawResidualRing := by
  rw [RawPoly.eval_balancedSum, rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize,
    rawOriginalPolynomial, RawPoly.eval_flatMap]
  simp [List.map_map, Function.comp_def, RawPoly.eval_normalize]

end PolyCounterexample.Blueprint.ShortWitness
