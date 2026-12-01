module

public import PolyCounterexample.Proof.Certificates.ShortWitness.KernelEvaluation
public import PolyCounterexample.Proof.Certificates.ShortWitness.SquaresSemantics

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

private theorem sum_cast {n m : ℕ} (h : n = m) (f : Fin n → CertificateRing) :
    ∑ i, f i = ∑ j : Fin m, f (Fin.cast h.symm j) := by
  subst m
  rfl

/-- Express the sum in the packet using the paper's fixed index set. -/
theorem RawPoly.eval_rawSquaresPolynomial :
    rawSquaresPolynomial.eval = ∑ i, weight i • certificateSquare (factor i) :=
  RawPoly.eval_rawSquaresPolynomial_list.trans
    ((list_sum_eq_sum_fin rawSquares RawSquare.semantics).trans
      (sum_cast rawSquares_length fun i ↦ (rawSquares.get i).semantics))

/-- Both exact table certificates give the same residual after evaluation. -/
theorem residual_of_packet {b s t : RawPoly}
    (hb : b.eval = rawBase.eval) (hs : s.eval = rawSquaresPolynomial.eval)
    (ht : t.eval = rawResidualRing) (packet : RawPoly.fastMerge b (RawPoly.scale (-1) s) = t) :
    certificateResidual weight factor = rawResidualRing := by
  have h := congrArg RawPoly.eval packet
  rw [RawPoly.eval_fastMerge, RawPoly.eval_scale, neg_one_smul, ← sub_eq_add_neg,
    hb, hs, ht, RawPoly.eval_rawBase, RawPoly.eval_rawSquaresPolynomial] at h
  exact h

end PolyCounterexample.Blueprint.ShortWitness
