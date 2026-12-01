module

public import PolyCounterexample.Spec.SectionThree
public import PolyCounterexample.Proof.Spectral.MatrixFiltering
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral.Filtering

open scoped BigOperators

/-- The exact drop in one scalar spectral energy summand. -/
theorem scalar_energy_drop (s : ℝ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    s^2 * (1 - s)^(2 * n) ≤
      s * (1 - s)^(2 * n) - s * (1 - s)^(2 * (n + 1)) := by
  have hp : 0 ≤ (1 - s)^(2 * n) := pow_nonneg (by linarith) _
  have hfactor : s^2 ≤ s^2 * (2 - s) := by nlinarith [sq_nonneg s]
  refine (mul_le_mul_of_nonneg_right hfactor hp).trans_eq ?_
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  ring

/-- The squared one-step displacement is dominated by the energy summand. -/
theorem scalar_step_sq_le_energy (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ((1 - s)^n - (1 - s)^(n + 1))^2 ≤ s * (1 - s)^(2 * n) := by
  have hp : 0 ≤ (1 - s)^(2 * n) := pow_nonneg (by linarith) _
  have hsq : s^2 ≤ s := by nlinarith
  have h := mul_le_mul_of_nonneg_right hsq hp
  rw [show n + 1 = n + 1 from rfl, pow_succ]
  convert h using 1
  all_goals ring_nf

/-- Squared displacement is at most the corresponding squared-norm loss. -/
theorem scalar_displacement_sq_le_mass_loss (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    (1 - (1 - s)^n)^2 ≤ 1 - (1 - s)^(2 * n) := by
  have hp := filter_power_bounds s hs0 hs1 n
  have hpow : ((1 - s)^n)^2 = (1 - s)^(2 * n) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [← hpow]
  nlinarith

/-- The scalar norm loss is bounded by twice the sum of energy summands. -/
theorem scalar_mass_loss_le_energy_sum (s : ℝ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    1 - (1 - s)^(2 * n) ≤ 2 * ∑ j ∈ Finset.range n, s * (1 - s)^(2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp : 0 ≤ (1 - s)^(2 * n) := pow_nonneg (by linarith) _
    have hstep : 1 - (1 - s)^(2 * (n + 1)) =
        (1 - (1 - s)^(2 * n)) + (2 * s - s^2) * (1 - s)^(2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      ring
    have hfactor : (2 * s - s^2) * (1 - s)^(2 * n) ≤
        2 * (s * (1 - s)^(2 * n)) := by
      have : 2 * s - s^2 ≤ 2 * s := by nlinarith [sq_nonneg s]
      convert mul_le_mul_of_nonneg_right this hp using 1
      all_goals ring
    rw [hstep]
    linarith

variable {ι : Type*} [Fintype ι]

/-- Filtered spectral energy is nonnegative for nonnegative weights in `[0,1]`. -/
theorem filteredEnergy_nonneg (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (n : ℕ) : 0 ≤ filteredEnergy w s n := by
  unfold filteredEnergy
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (hs i).1)
    (pow_nonneg (by linarith [(hs i).2]) _)

/-- The spectral residual hypothesis gives the one-step energy recurrence. -/
theorem filteredEnergy_step (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (lam r : ℝ) (n : ℕ)
    (hpoly : -r ≤ ∑ i, w i * ((s i)^2 - lam * s i) * (1 - s i)^(2 * n)) :
    filteredEnergy w s (n + 1) ≤ (1 - lam) * filteredEnergy w s n + r := by
  have hdrop : (∑ i, w i * (s i)^2 * (1 - s i)^(2 * n)) ≤
      filteredEnergy w s n - filteredEnergy w s (n + 1) := by
    calc
      _ ≤ ∑ i, w i * (s i * (1 - s i)^(2 * n) -
          s i * (1 - s i)^(2 * (n + 1))) := by
        apply Finset.sum_le_sum
        intro i _
        have h := scalar_energy_drop (s i) (hs i).1 (hs i).2 n
        convert mul_le_mul_of_nonneg_left h (hw i) using 1
        all_goals ring
      _ = filteredEnergy w s n - filteredEnergy w s (n + 1) := by
        unfold filteredEnergy
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hpoly' : (∑ i, w i * ((s i)^2 - lam * s i) * (1 - s i)^(2 * n)) =
      (∑ i, w i * (s i)^2 * (1 - s i)^(2 * n)) - lam * filteredEnergy w s n := by
    unfold filteredEnergy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpoly'] at hpoly
  linarith

/-- Closed-form bound obtained by iterating the scalar energy recurrence. -/
theorem filteredEnergy_le (w s : ι → ℝ) (lam r : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hr : 0 ≤ r) (n : ℕ)
    (hstep : ∀ j, filteredEnergy w s (j + 1) ≤ (1 - lam) * filteredEnergy w s j + r) :
    filteredEnergy w s n ≤ (1 - lam)^n * filteredEnergy w s 0 + r / lam := by
  have hq0 : 0 ≤ 1 - lam := by linarith
  have hq1 : 1 - lam ≤ 1 := by linarith
  have hratio : 0 ≤ r / lam := div_nonneg hr hl0.le
  induction n with
  | zero => simpa using hratio
  | succ n ih =>
    have h := (hstep n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
    have hid : (1 - lam) * (r / lam) + r = r / lam := by
      field_simp
      ring
    rw [pow_succ]
    exact h.trans_eq (by rw [mul_add, add_assoc, hid]; ring)

/-- A division-free prefix bound, with the telescoping initial energy on the right. -/
theorem filteredEnergy_prefix_mul_le (w s : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (_hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (lam r : ℝ) (n : ℕ)
    (hstep : ∀ j, filteredEnergy w s (j + 1) ≤ (1 - lam) * filteredEnergy w s j + r) :
    lam * (∑ j ∈ Finset.range n, filteredEnergy w s j) ≤
      filteredEnergy w s 0 - filteredEnergy w s n + (n : ℝ) * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hstep n
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    nlinarith

/-- The sum of the first `n` scalar spectral energies. -/
theorem filteredEnergy_prefix_le (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (lam r : ℝ) (hl0 : 0 < lam) (n : ℕ)
    (hstep : ∀ j, filteredEnergy w s (j + 1) ≤ (1 - lam) * filteredEnergy w s j + r) :
    (∑ j ∈ Finset.range n, filteredEnergy w s j) ≤
      filteredEnergy w s 0 / lam + (n : ℝ) * (r / lam) := by
  have h := filteredEnergy_prefix_mul_le w s hw hs lam r n hstep
  have hn := filteredEnergy_nonneg w s hw hs n
  rw [show filteredEnergy w s 0 / lam + (n : ℝ) * (r / lam) =
    (filteredEnergy w s 0 + (n : ℝ) * r) / lam by ring]
  apply (le_div_iff₀ hl0).mpr
  nlinarith

/-- Finite-sum norm loss, bounded by the scalar energy prefix. -/
theorem mass_loss_le_two_energy_prefix (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (n : ℕ) :
    (∑ i, w i * (1 - (1 - s i)^(2 * n))) ≤
      2 * ∑ j ∈ Finset.range n, filteredEnergy w s j := by
  calc
    _ ≤ ∑ i, w i * (2 * ∑ j ∈ Finset.range n, s i * (1 - s i)^(2 * j)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (scalar_mass_loss_le_energy_sum (s i) (hs i).1 (hs i).2 n) (hw i)
    _ = ∑ i, ∑ j ∈ Finset.range n, 2 * (w i * s i * (1 - s i)^(2 * j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j ∈ Finset.range n, ∑ i, 2 * (w i * s i * (1 - s i)^(2 * j)) :=
      Finset.sum_comm
    _ = 2 * ∑ j ∈ Finset.range n, filteredEnergy w s j := by
      rw [Finset.mul_sum]
      unfold filteredEnergy
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]

/-- Squared displacement is bounded by the same finite spectral norm loss. -/
theorem displacementSq_le_mass_loss (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (n : ℕ) :
    displacementSq w s n ≤ ∑ i, w i * (1 - (1 - s i)^(2 * n)) := by
  unfold displacementSq
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (scalar_displacement_sq_le_mass_loss (s i) (hs i).1 (hs i).2 n) (hw i)

/-- The initial spectral energy is at most the total spectral mass. -/
theorem filteredEnergy_zero_le_one (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1) :
    filteredEnergy w s 0 ≤ 1 := by
  have hsum : filteredEnergy w s 0 ≤ ∑ i, w i := by
    unfold filteredEnergy
    simp only [Nat.mul_zero, pow_zero, mul_one]
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hs i).2 (hw i)
  exact hsum.trans hmass

/-- After time `k`, the uniform energy envelope no longer contains the initial energy. -/
theorem filteredEnergy_tail_le (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (lam r : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (_hr : 0 ≤ r)
    (henergy : ∀ n, filteredEnergy w s n ≤
      (1 - lam)^n * filteredEnergy w s 0 + r / lam) (k j : ℕ) :
    filteredEnergy w s (k + j) ≤ (1 - lam)^k + r / lam := by
  have hq0 : 0 ≤ 1 - lam := by linarith
  have hq1 : 1 - lam ≤ 1 := by linarith
  have hE0 := filteredEnergy_zero_le_one w s hw hs hmass
  have hpow : (1 - lam)^(k + j) ≤ (1 - lam)^k :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hprod : (1 - lam)^(k + j) * filteredEnergy w s 0 ≤ (1 - lam)^k := by
    calc
      _ ≤ (1 - lam)^(k + j) * 1 :=
        mul_le_mul_of_nonneg_left hE0 (pow_nonneg hq0 _)
      _ ≤ (1 - lam)^k := by simpa using hpow
  have h := henergy (k + j)
  linarith

/-- The squared `k`-step power difference, using Cauchy--Schwarz on scalar steps. -/
theorem powerDifferenceSq_le_energy_tail (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (k : ℕ) (B : ℝ)
    (hE : ∀ j ∈ Finset.range k, filteredEnergy w s (k + j) ≤ B) :
    powerDifferenceSq w s (2 * k) k ≤ (k : ℝ)^2 * B := by
  have hpoint (i : ι) : ((1 - s i)^(2 * k) - (1 - s i)^k)^2 ≤
      (k : ℝ) * ∑ j ∈ Finset.range k, s i * (1 - s i)^(2 * (k + j)) := by
    have ha0 : 0 ≤ 1 - s i := by linarith [(hs i).2]
    have ha1 : 1 - s i ≤ 1 := by linarith [(hs i).1]
    have htel : (∑ j ∈ Finset.range k,
        ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1))) =
        (1 - s i)^k - (1 - s i)^(2 * k) := by
      simpa only [two_mul, Nat.add_zero, Nat.add_assoc] using
        (Finset.sum_range_sub' (fun j : ℕ => (1 - s i)^(k + j)) k)
    have hsteps : (∑ j ∈ Finset.range k,
        ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1))^2) ≤
        ∑ j ∈ Finset.range k, s i * (1 - s i)^(2 * (k + j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact scalar_step_sq_le_energy (s i) (hs i).1 (hs i).2 (k + j)
    have hcauchy : (∑ j ∈ Finset.range k,
        ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1)))^2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k,
          ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1))^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range k)
        (f := fun j => (1 - s i)^(k + j) - (1 - s i)^(k + j + 1)))
    calc
      ((1 - s i)^(2 * k) - (1 - s i)^k)^2 =
          ((1 - s i)^k - (1 - s i)^(2 * k))^2 := by ring
      _ = (∑ j ∈ Finset.range k,
          ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1)))^2 := by rw [htel]
      _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k,
          ((1 - s i)^(k + j) - (1 - s i)^(k + j + 1))^2 := hcauchy
      _ ≤ _ := mul_le_mul_of_nonneg_left hsteps (Nat.cast_nonneg k)
  unfold powerDifferenceSq
  calc
    _ ≤ ∑ i, w i * ((k : ℝ) *
        ∑ j ∈ Finset.range k, s i * (1 - s i)^(2 * (k + j))) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hpoint i) (hw i)
    _ = (k : ℝ) * ∑ j ∈ Finset.range k, filteredEnergy w s (k + j) := by
      simp only [filteredEnergy, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (k : ℝ) * ∑ _j ∈ Finset.range k, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE) (Nat.cast_nonneg k)
    _ = (k : ℝ)^2 * B := by simp; ring

end PolyCounterexample.Spectral.Filtering

namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators

/-- All conclusions of the manuscript lemma `lem:energyiteration`. -/
theorem blueprint_energy_iteration : BlueprintEnergyIteration := by
  intro d m _ _ U lam r hl0 hl1 hr hin X hX
  let D := markovResolution U
  let x := finiteMatrixHilbertEquiv d X
  let w := D.weight x
  let s := D.value
  have hw : ∀ i, 0 ≤ w i := D.weight_nonneg x
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 :=
    D.value_range (markovHilbertDefect_nonneg U) (markovHilbertDefect_le_one U)
  have hmass : (∑ i, w i) ≤ 1 := markovResolution_mass U X hX
  have hpoly (n : ℕ) : -r ≤ ∑ i, w i * ((s i)^2 - lam * s i) * (1 - s i)^(2 * n) := by
    simpa only [w, s, D, x] using markovResolution_filtered_polynomial U lam r hin n X hX
  have hstep (n : ℕ) : Filtering.filteredEnergy w s (n + 1) ≤
      (1 - lam) * Filtering.filteredEnergy w s n + r :=
    Filtering.filteredEnergy_step w s hw hs lam r n (hpoly n)
  have hEnergy (n : ℕ) : Filtering.filteredEnergy w s n ≤
      (1 - lam)^n * Filtering.filteredEnergy w s 0 + r / lam :=
    Filtering.filteredEnergy_le w s lam r hl0 hl1 hr n hstep
  have henergy (n : ℕ) : matrixMarkovEnergy U ((matrixLazyMarkov U ^ n) X) ≤
      (1 - lam)^n * matrixMarkovEnergy U X + r / lam := by
    rw [markovResolution_filtered_energy, markovResolution_energy]
    simpa [Filtering.filteredEnergy, Filtering.energy] using hEnergy n
  have hnorm_zero : hsNorm X^2 = ∑ i, w i := by
    rw [← finiteMatrixHilbert_norm]
    exact (D.weight_sum x).symm
  have hnorm (n : ℕ) : hsNorm ((matrixLazyMarkov U ^ n) X)^2 =
      ∑ i, w i * (1 - s i)^(2 * n) := by
    rw [← finiteMatrixHilbert_norm, matrixMarkov_filter_hilbert]
    change ‖((1 - markovHilbertDefect U)^n) x‖^2 = _
    rw [← D.weight_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.filter_weight]
  refine ⟨?_, ?_⟩
  · intro n
    dsimp only
    have hprefix : (∑ j ∈ Finset.range n, Filtering.filteredEnergy w s j) ≤
        Filtering.filteredEnergy w s 0 / lam + (n : ℝ) * (r / lam) :=
      Filtering.filteredEnergy_prefix_le w s hw hs lam r hl0 n hstep
    have hbudget : 2 * (∑ j ∈ Finset.range n, Filtering.filteredEnergy w s j) ≤
        2 / lam * matrixMarkovEnergy U X + 2 * (n : ℝ) * r / lam := by
      rw [markovResolution_energy]
      calc
        _ ≤ 2 * (Filtering.filteredEnergy w s 0 / lam + (n : ℝ) * (r / lam)) :=
          mul_le_mul_of_nonneg_left hprefix (by norm_num)
        _ = _ := by simp [Filtering.filteredEnergy, Filtering.energy]; ring
    have hloss := Filtering.mass_loss_le_two_energy_prefix w s hw hs n
    refine ⟨henergy n, ?_, ?_⟩
    · rw [hnorm_zero, hnorm]
      have hrewrite : (∑ i, w i) - (∑ i, w i * (1 - s i)^(2 * n)) =
          ∑ i, w i * (1 - (1 - s i)^(2 * n)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hrewrite]
      exact hloss.trans hbudget
    · have hD : 0 ≤ Filtering.displacementSq w s n := by
        unfold Filtering.displacementSq
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
      rw [markovResolution_displacement, Real.sq_sqrt hD]
      exact (Filtering.displacementSq_le_mass_loss w s hw hs n).trans (hloss.trans hbudget)
  · intro k _hk
    dsimp only
    have hq0 : 0 ≤ 1 - lam := by linarith
    have hA : 0 ≤ (1 - lam)^k + r / lam :=
      add_nonneg (pow_nonneg hq0 _) (div_nonneg hr hl0.le)
    have htail (j : ℕ) : Filtering.filteredEnergy w s (k + j) ≤ (1 - lam)^k + r / lam :=
      Filtering.filteredEnergy_tail_le w s hw hs hmass lam r hl0 hl1 hr hEnergy k j
    refine ⟨?_, ?_⟩
    · rw [Real.sq_sqrt hA, markovResolution_filtered_energy]
      simpa using htail 0
    · rw [markovResolution_power_difference]
      have hpd : Filtering.powerDifferenceSq w s (2 * k) k ≤
          (k : ℝ)^2 * (Real.sqrt ((1 - lam)^k + r / lam))^2 := by
        apply Filtering.powerDifferenceSq_le_energy_tail w s hw hs
        intro j hj
        rw [Real.sq_sqrt hA]
        exact htail j
      have hsqrt := Real.sqrt_le_sqrt hpd
      have hkβ : 0 ≤ (k : ℝ) * Real.sqrt ((1 - lam)^k + r / lam) :=
        mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
      rw [show (k : ℝ)^2 * (Real.sqrt ((1 - lam)^k + r / lam))^2 =
        ((k : ℝ) * Real.sqrt ((1 - lam)^k + r / lam))^2 by ring,
        Real.sqrt_sq hkβ] at hsqrt
      exact hsqrt

end PolyCounterexample.Spectral
