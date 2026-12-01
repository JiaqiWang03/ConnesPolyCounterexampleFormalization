module

public import PolyCounterexample.Spec.Filtering
public import PolyCounterexample.Proof.Spectral.FiniteSpectralResolution
public import ThomGame.Analysis.MatrixMarkovPowers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

/-- The Markov defect as an operator on matrix Hilbert space. -/
def markovHilbertDefect : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  1 - lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))

theorem markovHilbertDefect_nonneg : 0 ≤ markovHilbertDefect U :=
  sub_nonneg.mpr (lazyHilbertAverage_le_one _)

theorem markovHilbertDefect_le_one : markovHilbertDefect U ≤ 1 :=
  sub_le_self _ (lazyHilbertAverage_nonneg _)

theorem markovHilbertDefect_symmetric : (markovHilbertDefect U).IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (markovHilbertDefect_nonneg U)).isSymmetric

/-- The canonical finite spectral resolution of the Markov defect. -/
def markovResolution : FiniteSpectralResolution (markovHilbertDefect U)
    (Fin (Module.finrank ℂ (FiniteMatrixHilbert d))) :=
  finiteSpectralResolution _ (markovHilbertDefect_symmetric U)

theorem matrixMarkovDefect_hilbert (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (matrixMarkovDefect U X) =
      markovHilbertDefect U (finiteMatrixHilbertEquiv d X) := by
  change finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) = _
  rw [map_sub, matrixLazyMarkov_hilbert]
  rfl

theorem markovResolution_energy (X : CMatrix d) :
    matrixMarkovEnergy U X =
      Filtering.energy ((markovResolution U).weight (finiteMatrixHilbertEquiv d X))
        (markovResolution U).value := by
  rw [matrixMarkovEnergy, ← finiteMatrixHilbert_inner, matrixMarkovDefect_hilbert]
  exact (markovResolution U).energy_formula _

theorem matrixMarkov_filter_hilbert (n : ℕ) (X : CMatrix d) :
    finiteMatrixHilbertEquiv d ((matrixLazyMarkov U ^ n) X) =
      ((1 - markovHilbertDefect U)^n) (finiteMatrixHilbertEquiv d X) := by
  rw [markovHilbertDefect, sub_sub_cancel, matrixLazyMarkov_pow_hilbert]

theorem markovResolution_filtered_energy (n : ℕ) (X : CMatrix d) :
    matrixMarkovEnergy U ((matrixLazyMarkov U ^ n) X) =
      Filtering.filteredEnergy ((markovResolution U).weight (finiteMatrixHilbertEquiv d X))
        (markovResolution U).value n := by
  rw [matrixMarkovEnergy, ← finiteMatrixHilbert_inner, matrixMarkovDefect_hilbert,
    matrixMarkov_filter_hilbert]
  exact (markovResolution U).filtered_energy_formula n _

theorem markovResolution_displacement (n : ℕ) (X : CMatrix d) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) =
      Real.sqrt (Filtering.displacementSq
        ((markovResolution U).weight (finiteMatrixHilbertEquiv d X)) (markovResolution U).value n) := by
  have he := (markovResolution U).displacement_formula n (finiteMatrixHilbertEquiv d X)
  rw [← matrixMarkov_filter_hilbert, ← map_sub, finiteMatrixHilbert_norm] at he
  rw [← he, Real.sqrt_sq (hsNorm_nonneg _)]

theorem markovResolution_power_difference (j k : ℕ) (X : CMatrix d) :
    hsNorm ((matrixLazyMarkov U ^ j) X - (matrixLazyMarkov U ^ k) X) =
      Real.sqrt (Filtering.powerDifferenceSq
        ((markovResolution U).weight (finiteMatrixHilbertEquiv d X)) (markovResolution U).value j k) := by
  have he := (markovResolution U).power_difference_formula j k (finiteMatrixHilbertEquiv d X)
  rw [← matrixMarkov_filter_hilbert, ← matrixMarkov_filter_hilbert, ← map_sub,
    finiteMatrixHilbert_norm] at he
  rw [← he, Real.sqrt_sq (hsNorm_nonneg _)]

theorem markovResolution_filtered_polynomial (lam δ : ℝ) (hin : MatrixSpectralInput U lam δ)
    (n : ℕ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    -δ ≤ ∑ i, (markovResolution U).weight (finiteMatrixHilbertEquiv d X) i *
      (((markovResolution U).value i)^2 - lam * (markovResolution U).value i) *
        (1 - (markovResolution U).value i)^(2 * n) := by
  have hp := hin ((matrixLazyMarkov U ^ n) X)
    ((matrixLazyMarkov_pow_matrixOpNorm_le U n X).trans hX)
  have he := (markovResolution U).filtered_polynomial_formula lam n (finiteMatrixHilbertEquiv d X)
  rw [← matrixMarkov_filter_hilbert] at he
  rw [← he]
  convert hp using 1
  rw [← finiteMatrixHilbert_inner, map_sub, map_smul, matrixMarkovDefect_hilbert,
    matrixMarkovDefect_hilbert]
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, Complex.coe_smul]

theorem markovResolution_mass (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    (∑ i, (markovResolution U).weight (finiteMatrixHilbertEquiv d X) i) ≤ 1 :=
  (markovResolution U).weight_mass_le _
    (by rw [finiteMatrixHilbert_norm]; exact (hsNorm_le_matrixOpNorm X).trans hX)

/-- Bound the low spectral energy of a matrix Markov defect using its
polynomial input inequality and decay budget. -/
theorem matrix_filtering_low_energy (κ lam δ μ : ℝ) (hκ : 0 < κ)
    (hκlam : 2 * κ ≤ lam) (hlam : lam ≤ 1) (cut : ℕ)
    (hin : MatrixSpectralInput U lam δ)
    (hbudget : δ + (1 - lam)^(2 * cut) ≤ κ * (1 - κ)^(2 * cut) * μ)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    Filtering.lowEnergy ((markovResolution U).weight (finiteMatrixHilbertEquiv d X))
      (markovResolution U).value κ ≤ μ :=
  Filtering.low_energy_le _ _ ((markovResolution U).weight_nonneg _)
    ((markovResolution U).value_range (markovHilbertDefect_nonneg U) (markovHilbertDefect_le_one U))
    (markovResolution_mass U X hX) κ lam δ μ hκ hκlam hlam cut
    (markovResolution_filtered_polynomial U lam δ hin cut X hX) hbudget

end PolyCounterexample.Spectral
