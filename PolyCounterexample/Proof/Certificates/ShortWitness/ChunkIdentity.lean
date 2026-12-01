module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareRoot
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Residuals.ResidualRoot
public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualAssembly
public import PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize
import Mathlib.Tactic

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity

open PolyCounterexample.Blueprint.ShortWitness

def base : RawPoly :=
  [
    ([], ((77 : ℚ) / 288)),
    ([-6], ((-143 : ℚ) / 3456)),
    ([-6, -6], ((1 : ℚ) / 576)),
    ([-6, -5], ((1 : ℚ) / 576)),
    ([-6, -4], ((1 : ℚ) / 576)),
    ([-6, -3], ((1 : ℚ) / 576)),
    ([-6, -2], ((1 : ℚ) / 576)),
    ([-6, -1], ((1 : ℚ) / 576)),
    ([-6, 1], ((1 : ℚ) / 576)),
    ([-6, 2], ((1 : ℚ) / 576)),
    ([-6, 3], ((1 : ℚ) / 576)),
    ([-6, 4], ((1 : ℚ) / 576)),
    ([-6, 5], ((1 : ℚ) / 576)),
    ([-5], ((-143 : ℚ) / 3456)),
    ([-5, -6], ((1 : ℚ) / 576)),
    ([-5, -5], ((1 : ℚ) / 576)),
    ([-5, -4], ((1 : ℚ) / 576)),
    ([-5, -3], ((1 : ℚ) / 576)),
    ([-5, -2], ((1 : ℚ) / 576)),
    ([-5, -1], ((1 : ℚ) / 576)),
    ([-5, 1], ((1 : ℚ) / 576)),
    ([-5, 2], ((1 : ℚ) / 576)),
    ([-5, 3], ((1 : ℚ) / 576)),
    ([-5, 4], ((1 : ℚ) / 576)),
    ([-5, 6], ((1 : ℚ) / 576)),
    ([-4], ((-143 : ℚ) / 3456)),
    ([-4, -6], ((1 : ℚ) / 576)),
    ([-4, -5], ((1 : ℚ) / 576)),
    ([-4, -4], ((1 : ℚ) / 576)),
    ([-4, -3], ((1 : ℚ) / 576)),
    ([-4, -2], ((1 : ℚ) / 576)),
    ([-4, -1], ((1 : ℚ) / 576)),
    ([-4, 1], ((1 : ℚ) / 576)),
    ([-4, 2], ((1 : ℚ) / 576)),
    ([-4, 3], ((1 : ℚ) / 576)),
    ([-4, 5], ((1 : ℚ) / 576)),
    ([-4, 6], ((1 : ℚ) / 576)),
    ([-3], ((-143 : ℚ) / 3456)),
    ([-3, -6], ((1 : ℚ) / 576)),
    ([-3, -5], ((1 : ℚ) / 576)),
    ([-3, -4], ((1 : ℚ) / 576)),
    ([-3, -3], ((1 : ℚ) / 576)),
    ([-3, -2], ((1 : ℚ) / 576)),
    ([-3, -1], ((1 : ℚ) / 576)),
    ([-3, 1], ((1 : ℚ) / 576)),
    ([-3, 2], ((1 : ℚ) / 576)),
    ([-3, 4], ((1 : ℚ) / 576)),
    ([-3, 5], ((1 : ℚ) / 576)),
    ([-3, 6], ((1 : ℚ) / 576)),
    ([-2], ((-143 : ℚ) / 3456)),
    ([-2, -6], ((1 : ℚ) / 576)),
    ([-2, -5], ((1 : ℚ) / 576)),
    ([-2, -4], ((1 : ℚ) / 576)),
    ([-2, -3], ((1 : ℚ) / 576)),
    ([-2, -2], ((1 : ℚ) / 576)),
    ([-2, -1], ((1 : ℚ) / 576)),
    ([-2, 1], ((1 : ℚ) / 576)),
    ([-2, 3], ((1 : ℚ) / 576)),
    ([-2, 4], ((1 : ℚ) / 576)),
    ([-2, 5], ((1 : ℚ) / 576)),
    ([-2, 6], ((1 : ℚ) / 576)),
    ([-1], ((-143 : ℚ) / 3456)),
    ([-1, -6], ((1 : ℚ) / 576)),
    ([-1, -5], ((1 : ℚ) / 576)),
    ([-1, -4], ((1 : ℚ) / 576)),
    ([-1, -3], ((1 : ℚ) / 576)),
    ([-1, -2], ((1 : ℚ) / 576)),
    ([-1, -1], ((1 : ℚ) / 576)),
    ([-1, 2], ((1 : ℚ) / 576)),
    ([-1, 3], ((1 : ℚ) / 576)),
    ([-1, 4], ((1 : ℚ) / 576)),
    ([-1, 5], ((1 : ℚ) / 576)),
    ([-1, 6], ((1 : ℚ) / 576)),
    ([1], ((-143 : ℚ) / 3456)),
    ([1, -6], ((1 : ℚ) / 576)),
    ([1, -5], ((1 : ℚ) / 576)),
    ([1, -4], ((1 : ℚ) / 576)),
    ([1, -3], ((1 : ℚ) / 576)),
    ([1, -2], ((1 : ℚ) / 576)),
    ([1, 1], ((1 : ℚ) / 576)),
    ([1, 2], ((1 : ℚ) / 576)),
    ([1, 3], ((1 : ℚ) / 576)),
    ([1, 4], ((1 : ℚ) / 576)),
    ([1, 5], ((1 : ℚ) / 576)),
    ([1, 6], ((1 : ℚ) / 576)),
    ([2], ((-143 : ℚ) / 3456)),
    ([2, -6], ((1 : ℚ) / 576)),
    ([2, -5], ((1 : ℚ) / 576)),
    ([2, -4], ((1 : ℚ) / 576)),
    ([2, -3], ((1 : ℚ) / 576)),
    ([2, -1], ((1 : ℚ) / 576)),
    ([2, 1], ((1 : ℚ) / 576)),
    ([2, 2], ((1 : ℚ) / 576)),
    ([2, 3], ((1 : ℚ) / 576)),
    ([2, 4], ((1 : ℚ) / 576)),
    ([2, 5], ((1 : ℚ) / 576)),
    ([2, 6], ((1 : ℚ) / 576)),
    ([3], ((-143 : ℚ) / 3456)),
    ([3, -6], ((1 : ℚ) / 576)),
    ([3, -5], ((1 : ℚ) / 576)),
    ([3, -4], ((1 : ℚ) / 576)),
    ([3, -2], ((1 : ℚ) / 576)),
    ([3, -1], ((1 : ℚ) / 576)),
    ([3, 1], ((1 : ℚ) / 576)),
    ([3, 2], ((1 : ℚ) / 576)),
    ([3, 3], ((1 : ℚ) / 576)),
    ([3, 4], ((1 : ℚ) / 576)),
    ([3, 5], ((1 : ℚ) / 576)),
    ([3, 6], ((1 : ℚ) / 576)),
    ([4], ((-143 : ℚ) / 3456)),
    ([4, -6], ((1 : ℚ) / 576)),
    ([4, -5], ((1 : ℚ) / 576)),
    ([4, -3], ((1 : ℚ) / 576)),
    ([4, -2], ((1 : ℚ) / 576)),
    ([4, -1], ((1 : ℚ) / 576)),
    ([4, 1], ((1 : ℚ) / 576)),
    ([4, 2], ((1 : ℚ) / 576)),
    ([4, 3], ((1 : ℚ) / 576)),
    ([4, 4], ((1 : ℚ) / 576)),
    ([4, 5], ((1 : ℚ) / 576)),
    ([4, 6], ((1 : ℚ) / 576)),
    ([5], ((-143 : ℚ) / 3456)),
    ([5, -6], ((1 : ℚ) / 576)),
    ([5, -4], ((1 : ℚ) / 576)),
    ([5, -3], ((1 : ℚ) / 576)),
    ([5, -2], ((1 : ℚ) / 576)),
    ([5, -1], ((1 : ℚ) / 576)),
    ([5, 1], ((1 : ℚ) / 576)),
    ([5, 2], ((1 : ℚ) / 576)),
    ([5, 3], ((1 : ℚ) / 576)),
    ([5, 4], ((1 : ℚ) / 576)),
    ([5, 5], ((1 : ℚ) / 576)),
    ([5, 6], ((1 : ℚ) / 576)),
    ([6], ((-143 : ℚ) / 3456)),
    ([6, -5], ((1 : ℚ) / 576)),
    ([6, -4], ((1 : ℚ) / 576)),
    ([6, -3], ((1 : ℚ) / 576)),
    ([6, -2], ((1 : ℚ) / 576)),
    ([6, -1], ((1 : ℚ) / 576)),
    ([6, 1], ((1 : ℚ) / 576)),
    ([6, 2], ((1 : ℚ) / 576)),
    ([6, 3], ((1 : ℚ) / 576)),
    ([6, 4], ((1 : ℚ) / 576)),
    ([6, 5], ((1 : ℚ) / 576)),
    ([6, 6], ((1 : ℚ) / 576))]

theorem base_eq :
    RawPoly.fastMerge (RawPoly.scale (1 / 576) rawDeltaSquared)
      (RawPoly.scale (-1 / 3456) rawDelta.normalize) = base := by
  decide +kernel

theorem eval_base : base.eval = rawBase.eval := by
  rw [← base_eq]
  simp only [RawPoly.eval_fastMerge, rawBase, RawPoly.eval_merge, RawPoly.eval_scale,
    RawPoly.eval_normalize]

theorem eval_squares : SquareRoot.table.eval = rawSquaresPolynomial.eval := by
  rw [SquareRoot.eval_raw]
  exact RawPoly.eval_rawSquaresPolynomial_list.symm

theorem eval_residual : ResidualRoot.table.eval = rawResidualRing := by
  rw [ResidualRoot.eval_raw, rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize,
    rawOriginalPolynomial, RawPoly.eval_flatMap]

theorem packet_identity :
    RawPoly.fastMerge base (RawPoly.scale (-1) SquareRoot.table) = ResidualRoot.table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

open PolyCounterexample.Blueprint
open scoped BigOperators

theorem eval_rawSquaresPolynomial :
    rawSquaresPolynomial.eval = ∑ i, weight i • certificateSquare (factor i) :=
  RawPoly.eval_rawSquaresPolynomial

/-- The chunked kernel certificate identifies the base-minus-squares and raw residuals. -/
theorem chunked_certificateResidual_eq_rawResidual :
    certificateResidual weight factor = rawResidualRing :=
  residual_of_packet eval_base eval_squares eval_residual packet_identity

#print axioms chunked_certificateResidual_eq_rawResidual

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity
