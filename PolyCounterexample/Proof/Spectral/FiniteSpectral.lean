module

public import PolyCounterexample.Spec.FiniteSpectral
public import PolyCounterexample.Proof.Spectral.FiniteThreeAverageEstimate
public import PolyCounterexample.Proof.Spectral.FiniteListAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis

/-- Proposition 3.2 with the original 375-word average, spectral constant
1/96 and error constant 2^80. All finite-group and transfer inputs are proved. -/
theorem finite_spectral_estimate : FiniteSpectralEstimate := by
  intro d _ U ε hε hU X hX
  have hc := finite_three_average_estimate U ε hε hU X hX
  simp only [quadraticReal, sub_apply, mul_apply_eq_comp, smul_apply] at hc
  rw [← finiteMatrixHilbert_inner, map_sub, map_smul,
    finiteMarkovDefect_hilbert, finiteMarkovDefect_hilbert]
  have hscalar : (1 / 96 : ℂ) = ((1 / 96 : ℝ) : ℂ) := by norm_num
  simpa only [hscalar, Complex.coe_smul] using hc

end PolyCounterexample.Spectral
