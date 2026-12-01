module

public import PolyCounterexample.Spec.Correction
public import PolyCounterexample.Proof.Spectral.CorrectedAveraging
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Assemble smoothing, corrected averaging, and the scalar-gap partition
into the full spectral correction estimate. -/
theorem spectral_correction_estimate : SpectralCorrectionEstimate := by
  intro d m _ _ U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  refine ⟨spectral_correction_smoothing U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin, ?_⟩
  obtain ⟨V, Q0, _, hedit⟩ := spectral_block_gap_correction U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  obtain ⟨Q, hne, _, _⟩ := Q0.exists_nonzero V
  let N := FilteringParameters.N lam theta
  let F0 := matrixMarkovPowerCP V N
  have hr0 := (FilteringParameters.r_pos hl0 ht0 ht1).le
  have hr1 := FilteringParameters.r_le_theta hl0 ht0 ht1
  have hedit' : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ (FilteringParameters.r lam theta)^2 := by
    nlinarith [sq_nonneg (FilteringParameters.r lam theta)]
  have herrors := corrected_averaging_errors U V lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin hedit'
  refine ⟨V, Q, F0, hne, by nlinarith, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact matrixLazyMarkov_pow_one V N
  · exact matrixLazyMarkov_pow_trace V N
  · exact matrixLazyMarkov_pow_pairing V N
  · intro i j X
    exact matrixLazyMarkov_pow_bimodule V N (Q.E i) X (Q.E j)
      (fun k => (Q.reducing i k).symm) (fun k => (Q.reducing j k).symm)
  · exact herrors.2.trans (by linarith)
  · exact herrors.1.trans (by linarith)
  · change matrixScalarMixingError Q.E (matrixLazyMarkov V ^ N) ≤ theta
    rw [matrixScalarMixingError_markov]
    exact ((Q.scalarCornerError_le (FilteringParameters.c_lt_one hl0 hl1).le hne N).trans
      (FilteringParameters.N_decay_c hl0 hl1 ht0)).trans (by linarith)

end PolyCounterexample.Spectral
