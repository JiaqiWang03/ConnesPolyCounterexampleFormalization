module

public import PolyCounterexample.Proof.Algebra.PolynomialMoments
public import PolyCounterexample.Proof.OperatorAlgebra.OperatorWitness
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- Uniformly close matrix moments would contradict positivity and the negative operator trace. -/
theorem original_moment_obstruction : OriginalMomentObstruction := by
  have hC := momentCoefficientBound_nonneg f
  have hpos : 0 < originalMomentTolerance := inv_pos.mpr (by positivity)
  refine ⟨hpos,?_⟩
  intro d hd xs hxs hnorm
  by_contra hn
  push_neg at hn
  have hclose : ∀ w ∈ f.coeff.support,
      ‖normalizedTrace (FreeMonoid.lift xs w)-originalMoments w‖ ≤ originalMomentTolerance := by
    intro w hw
    exact (hn w ((support_word_length hw).trans_eq main_counterexample.2.2.1)).le
  have hp := polynomialMoment_close (fun w => normalizedTrace (FreeMonoid.lift xs w)) originalMoments f hclose
  have hmom := polynomialMoment_eval (matrixTraceAdd d) xs f
  have homom := polynomialMoment_eval GroupModel.regularTrace.toAddMonoidHom operatorTuple f
  change polynomialMoment (fun w => normalizedTrace (FreeMonoid.lift xs w)) f = _ at hmom
  change polynomialMoment originalMoments f = _ at homom
  rw [hmom,homom] at hp
  change ‖normalizedTrace (eval xs f)-GroupModel.regularTrace (eval operatorTuple f)‖ ≤ _ at hp
  rw [concrete_operator_negative] at hp
  have hlt : momentCoefficientBound f*originalMomentTolerance < 1 := by
    change momentCoefficientBound f*(momentCoefficientBound f+1)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hreal := Complex.re_le_norm (normalizedTrace (eval xs f)-(-1))
  have hm := matrix_positive d hd xs hxs hnorm
  norm_num only [Complex.sub_re,Complex.neg_re,Complex.one_re] at hreal
  linarith

/-- The original operator moments cannot be approximated by finite matrix moments. -/
theorem original_not_matrix_approximable : ¬ MatrixMomentApproximation originalMoments := by
  intro h
  obtain ⟨d,hd,xs,hsa,hnorm,hm⟩ := h 72 originalMomentTolerance original_moment_obstruction.1
  obtain ⟨w,hw,hbad⟩ := original_moment_obstruction.2 d hd xs hsa hnorm
  exact (hm w hw).not_ge hbad

end PolyCounterexample
