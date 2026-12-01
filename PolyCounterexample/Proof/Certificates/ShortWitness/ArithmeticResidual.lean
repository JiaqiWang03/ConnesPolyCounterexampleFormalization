module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Arithmetic
public import PolyCounterexample.Proof.Certificates.ShortWitness.Squares
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- Sparse raw-data representation of the certificate Laplacian. -/
def rawDelta : RawPoly :=
  [([], 12), ([1], -1), ([-1], -1), ([2], -1), ([-2], -1), ([3], -1),
    ([-3], -1), ([4], -1), ([-4], -1), ([5], -1), ([-5], -1), ([6], -1), ([-6], -1)]

def rawDeltaSquared : RawPoly := RawPoly.normalize (RawPoly.product rawDelta rawDelta)

/-- The weighted Laplacian square and linear correction forming the base polynomial. -/
def rawBase : RawPoly :=
  RawPoly.merge (RawPoly.scale (1 / 576) rawDeltaSquared) (RawPoly.scale (-1 / 3456) rawDelta)

/-- The raw sum of all weighted squares in the certificate packet. -/
def rawSquaresPolynomial : RawPoly := RawPoly.mergeAll (rawSquares.map RawPoly.weightedSquare)

theorem RawPoly.eval_rawDelta : rawDelta.eval = certificateDelta := by
  norm_num [rawDelta, RawPoly.eval, certificateDelta, RawWord.toGroup, RawWord.letter,
    Fin.sum_univ_six]
  abel

theorem RawPoly.eval_rawDeltaSquared : rawDeltaSquared.eval = certificateDelta ^ 2 := by
  rw [rawDeltaSquared, RawPoly.eval_normalize, RawPoly.eval_product, RawPoly.eval_rawDelta,
    pow_two]

/-- The raw base evaluates to the scaled Laplacian expression used by the certificate. -/
theorem RawPoly.eval_rawBase : rawBase.eval =
    (1 / 24 ^ 2 : ℚ) • (certificateDelta ^ 2 - (1 / 6 : ℚ) • certificateDelta) := by
  rw [rawBase, RawPoly.eval_merge, RawPoly.eval_scale, RawPoly.eval_scale,
    RawPoly.eval_rawDeltaSquared, RawPoly.eval_rawDelta]
  module

theorem list_sum_eq_sum_fin {β : Type*} {A : Type*} [AddCommMonoid A]
    (l : List β) (f : β → A) : (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_cons_zero]
      congr 1

/-- The raw sum of weighted squares evaluates to the sum of their semantics. -/
theorem RawPoly.eval_rawSquaresPolynomial_list :
    rawSquaresPolynomial.eval = (rawSquares.map RawSquare.semantics).sum := by
  rw [rawSquaresPolynomial, RawPoly.eval_mergeAll, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness
