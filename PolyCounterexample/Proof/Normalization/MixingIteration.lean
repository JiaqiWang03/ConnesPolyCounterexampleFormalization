module

public import PolyCounterexample.Proof.Normalization.AverageEnergy
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Spec.SectionFour
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix Blueprint
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- Filtering contracts the Hilbert--Schmidt mass by at least the squared displacement. -/
theorem hsNorm_sub_lazyMarkov_pow_sq_le (V : Fin m → UnitaryMatrix d) (l : ℕ) (Y : CMatrix d) :
    hsNorm (Y - (matrixLazyMarkov V ^ l) Y) ^ 2 ≤
      hsNorm Y ^ 2 - hsNorm ((matrixLazyMarkov V ^ l) Y) ^ 2 := by
  let D := Spectral.markovResolution V
  let x := finiteMatrixHilbertEquiv d Y
  let w := D.weight x
  let s := D.value
  have hw : ∀ i, 0 ≤ w i := D.weight_nonneg x
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 :=
    D.value_range (Spectral.markovHilbertDefect_nonneg V) (Spectral.markovHilbertDefect_le_one V)
  have hD : 0 ≤ Spectral.Filtering.displacementSq w s l := by
    unfold Spectral.Filtering.displacementSq
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have hnorm_zero : hsNorm Y ^ 2 = ∑ i, w i := by
    rw [← finiteMatrixHilbert_norm]
    exact (D.weight_sum x).symm
  have hnorm (n : ℕ) : hsNorm ((matrixLazyMarkov V ^ n) Y) ^ 2 =
      ∑ i, w i * (1 - s i) ^ (2 * n) := by
    rw [← finiteMatrixHilbert_norm, Spectral.matrixMarkov_filter_hilbert]
    change ‖((1 - Spectral.markovHilbertDefect V) ^ n) x‖ ^ 2 = _
    rw [← D.weight_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.filter_weight]
  rw [Spectral.markovResolution_displacement, Real.sq_sqrt hD]
  calc
    _ ≤ ∑ i, w i * (1 - (1 - s i) ^ (2 * l)) :=
      Spectral.Filtering.displacementSq_le_mass_loss w s hw hs l
    _ = hsNorm Y ^ 2 - hsNorm ((matrixLazyMarkov V ^ l) Y) ^ 2 := by
      rw [hnorm_zero, hnorm, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The forward one-sided mixing bound from the two pointwise filtered-step estimates. -/
theorem forward_mixing_of_pointwise_bounds (V : Fin m → UnitaryMatrix d) (lam r : ℝ)
    (hlam : 0 < lam) (hlam1 : lam < 1) (hr : 0 ≤ r) (hin : MatrixSpectralInput V lam r)
    (l n : ℕ) (_hl : 1 ≤ l) (_hn : 1 ≤ n)
    (hstep : ∀ Y : CMatrix d, matrixOpNorm Y ≤ 1 →
      hsNorm ((matrixLazyMarkov V ^ l) (forwardAverage V Y) - (matrixLazyMarkov V ^ l) Y) ≤
        Real.sqrt (mixingBeta lam r l))
    (hsq : ∀ Y : CMatrix d, matrixOpNorm Y ≤ 1 →
      |hsNorm ((matrixLazyMarkov V ^ l) (forwardAverage V Y)) ^ 2 -
        hsNorm ((matrixLazyMarkov V ^ l) Y) ^ 2| ≤ 2 * mixingBeta lam r l) :
    matrixMixedNorm (forwardAverage V ^ n - matrixLazyMarkov V ^ l) ≤ mixingError lam r l n := by
  let A := forwardAverage V
  let F := matrixLazyMarkov V ^ l
  let β := mixingBeta lam r l
  let q := 1 - lam / 2
  let c := (l : ℝ) * r + 2 * β
  let B := (2 * (l : ℝ) * r + 4 * β) / lam
  let f := fun Y : CMatrix d ↦ hsNorm Y ^ 2 - hsNorm (F Y) ^ 2
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hqc : q * B + c = B := by
    dsimp [q, B, c]
    field_simp
    ring
  have hrec (Y : CMatrix d) (hY : matrixOpNorm Y ≤ 1) : f (A Y) ≤ q * f Y + c := by
    have hd := forwardAverage_dissipation V Y
    have hupper : -(2 * β) ≤ hsNorm (F (A Y)) ^ 2 - hsNorm (F Y) ^ 2 :=
      (abs_le.mp (hsq Y hY)).1
    have henergy := (Spectral.blueprint_energy_iteration d m V lam r hlam hlam1 hr hin Y hY).1 l
    have he : f Y ≤
        2 / lam * matrixMarkovEnergy V Y + 2 * (l : ℝ) * r / lam := henergy.2.1
    have he' : lam * f Y ≤
        2 * matrixMarkovEnergy V Y + 2 * (l : ℝ) * r := by
      calc
        _ ≤ lam * (2 / lam * matrixMarkovEnergy V Y + 2 * (l : ℝ) * r / lam) :=
          mul_le_mul_of_nonneg_left he hlam.le
        _ = _ := by field_simp
    change hsNorm (A Y) ^ 2 + matrixMarkovEnergy V Y ≤ hsNorm Y ^ 2 at hd
    have hElower : lam / 2 * f Y - (l : ℝ) * r ≤ matrixMarkovEnergy V Y := by
      linarith only [he']
    calc
      f (A Y) ≤ f Y - matrixMarkovEnergy V Y + 2 * β := by
        have hd' : hsNorm (A Y) ^ 2 ≤ hsNorm Y ^ 2 - matrixMarkovEnergy V Y := by
          linarith only [hd]
        have hu' : -hsNorm (F (A Y)) ^ 2 ≤ -hsNorm (F Y) ^ 2 + 2 * β := by
          linarith only [hupper]
        dsimp only [f]
        convert add_le_add hd' hu' using 1
        all_goals ring
      _ ≤ f Y - (lam / 2 * f Y - (l : ℝ) * r) + 2 * β := by linarith
      _ = q * f Y + c := by dsimp only [q, c]; ring
  apply matrixMixedNorm_le_of_unit_bound _ _ (by unfold mixingError; positivity)
  intro X hX
  have hXnorm : hsNorm X ≤ 1 := (hsNorm_le_matrixOpNorm X).trans hX
  have hloss (k : ℕ) : f ((A ^ k) X) ≤ q ^ k + B := by
    induction k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      have hsquare : hsNorm X ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (hsNorm_nonneg X) zero_le_one).mpr hXnorm
      dsimp only [f]
      nlinarith [sq_nonneg (hsNorm (F X))]
    | succ k ih =>
      have hY : matrixOpNorm ((A ^ k) X) ≤ 1 := (forwardAverage_pow_opNorm_le V k X).trans hX
      have hr := hrec ((A ^ k) X) hY
      have hm := mul_le_mul_of_nonneg_left ih hq
      rw [pow_succ', Module.End.mul_apply, pow_succ]
      nlinarith
  have hdisplacement : hsNorm ((A ^ n) X - F ((A ^ n) X)) ≤ Real.sqrt (q ^ n) + Real.sqrt B := by
    have hdisp := hsNorm_sub_lazyMarkov_pow_sq_le V l ((A ^ n) X)
    change hsNorm ((A ^ n) X - F ((A ^ n) X)) ^ 2 ≤ f ((A ^ n) X) at hdisp
    have hsqrt := Real.sqrt_le_sqrt (hdisp.trans (hloss n))
    rw [Real.sqrt_sq (hsNorm_nonneg _)] at hsqrt
    apply hsqrt.trans
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [add_sq, Real.sq_sqrt (add_nonneg (pow_nonneg hq n) hB),
      Real.sq_sqrt (pow_nonneg hq n), Real.sq_sqrt hB]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (q ^ n)) (Real.sqrt_nonneg B)]
  have htelescope (k : ℕ) :
      F ((A ^ k) X) - F X = ∑ j ∈ Finset.range k, (F (A ((A ^ j) X)) - F ((A ^ j) X)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [pow_succ', Module.End.mul_apply]
      abel
  have hfiltered : hsNorm (F ((A ^ n) X) - F X) ≤ (n : ℝ) * Real.sqrt β := by
    rw [htelescope]
    calc
      _ ≤ ∑ j ∈ Finset.range n, hsNorm (F (A ((A ^ j) X)) - F ((A ^ j) X)) :=
        hsNorm_finset_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, Real.sqrt β := by
        apply Finset.sum_le_sum
        intro j _
        exact hstep ((A ^ j) X) ((forwardAverage_pow_opNorm_le V j X).trans hX)
      _ = (n : ℝ) * Real.sqrt β := by simp
  have htri := hsNorm_add_le ((A ^ n) X - F ((A ^ n) X)) (F ((A ^ n) X) - F X)
  rw [sub_add_sub_cancel] at htri
  change hsNorm ((A ^ n - F) X) ≤ mixingError lam r l n
  rw [LinearMap.sub_apply]
  unfold mixingError
  dsimp only
  exact htri.trans (add_le_add hdisplacement hfiltered)

end PolyCounterexample.Normalization
