module

public import PolyCounterexample.Proof.Spectral.BlockTransport
public import PolyCounterexample.Proof.Spectral.UnitaryEditParameters
public import ThomGame.Analysis.MatrixALTLemma4_2
public import ThomGame.Analysis.MatrixScalarGapPartition
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- Compare a corrected doubled tuple with two intermediate tuples using the
Hilbert--Schmidt squared-distance inequality. -/
theorem doubled_tuple_perturbation (U W : Fin m → UnitaryMatrix d)
    (T : Fin (m + m) → UnitaryMatrix d) :
    (∑ j, hsNorm ((T j).val - (Fin.append U U j).val)^2) ≤
      2 * (∑ j, hsNorm ((T j).val - (Fin.append W W j).val)^2) +
      4 * ∑ j, hsNorm ((W j).val - (U j).val)^2 := by
  have hj (j : Fin (m + m)) : hsNorm ((T j).val - (Fin.append U U j).val)^2 ≤
      2 * hsNorm ((T j).val - (Fin.append W W j).val)^2 +
      2 * hsNorm ((Fin.append W W j).val - (Fin.append U U j).val)^2 := by
    have he : (T j).val - (Fin.append U U j).val =
        ((T j).val - (Fin.append W W j).val) +
          ((Fin.append W W j).val - (Fin.append U U j).val) := by abel
    rw [he]
    exact rectHSNorm_add_sq_le d _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  have hd : (∑ j, hsNorm ((Fin.append W W j).val - (Fin.append U U j).val)^2) =
      2 * ∑ j, hsNorm ((W j).val - (U j).val)^2 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd] at hs
  linarith

/-- The corrected doubled tuple has the paper's scalar gap on every
nonzero block and the original edit budget. The refinement may include
zero entries, which can be removed without changing its sum or bounds. -/
theorem spectral_block_gap_correction (U : Fin m → UnitaryMatrix d) (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    ∃ T : Fin (m + m) → UnitaryMatrix d,
    ∃ Q : MatrixScalarGapPartition T (FilteringParameters.c lam), Q.n ≤ 9 * d ∧
      (∑ j, hsNorm ((T j).val - (Fin.append U U j).val)^2) ≤
        5 * (FilteringParameters.r lam theta)^2 / 8 := by
  obtain ⟨D⟩ := spectral_orthogonal_data U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  have hκ := FilteringParameters.kappa_pos hl0
  have hκ1 := (FilteringParameters.kappa_lt_one hl1).le
  obtain ⟨W, hWred, hWdist⟩ := D.exists_reducing_tuple
  let ξ := D.blockError W
  have hsumξ : (∑ i, ξ i) ≤ 72 * D.energySum +
      3 * 2^19 * FilteringParameters.gamma m lam theta / (FilteringParameters.kappa lam)^2 :=
    D.blockError_sum_le W hκ hWdist
  obtain ⟨E, T, hE, hEorth, hEsum, _, hred, hbad, _, _, _, hdist, hgap⟩ :=
    exists_matrixPartition_ALT_lemma4_2 W D.partition D.partition_projection D.partition_orthogonal
      D.partition_sum hWred (show 0 < FilteringParameters.kappa lam / 1024 by positivity)
      ξ (D.blockError_nonneg W)
      (fun i q hq hqP hqr => D.reducing_half_expansion W hκ.le hκ1 i hq hqP hqr)
  have hgap' : ∀ i, E (some i) ≠ 0 → ∀ X : CMatrix d, E (some i) * X = X → X * E (some i) = X →
      FilteringParameters.c lam * hsNorm (X - (normalizedTrace X / normalizedTrace (E (some i))) • E (some i))^2 ≤
        matrixCoordinateEnergy T X := by
    intro i hi X hleft hright
    convert hgap i hi X hleft hright using 1
    unfold FilteringParameters.c
    ring
  obtain ⟨Q, hQ⟩ := exists_matrixScalarGapPartition_refinement T (FilteringParameters.c lam)
    E hE hEorth hEsum hred hbad hgap'
  refine ⟨T, Q, by rw [hQ]; have := D.selected.steps_le; omega, ?_⟩
  have hK := FilteringParameters.K0_pos (m := m) hl0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hbudget : (∑ j, hsNorm ((T j).val - (Fin.append U U j).val)^2) ≤
      FilteringParameters.K0 m lam * (∑ i, ξ i) +
      16 * (m : ℝ) * matrixTraceReal d (D.partition none) + 128 * (m : ℝ) * D.energySum := by
    have he := doubled_tuple_perturbation U W T
    have hd := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 2)
    have hw := mul_le_mul_of_nonneg_left hWdist (by norm_num : (0 : ℝ) ≤ 4)
    have halg : 2 * (2 * (m : ℝ) * (∑ i, ξ i) + 8 * (m : ℝ) * matrixTraceReal d (D.partition none) +
        128 * (m : ℝ) * (∑ i, ξ i) / (FilteringParameters.kappa lam / 1024)) +
        4 * (32 * (m : ℝ) * D.energySum) =
      FilteringParameters.K0 m lam * (∑ i, ξ i) +
        16 * (m : ℝ) * matrixTraceReal d (D.partition none) + 128 * (m : ℝ) * D.energySum := by
      unfold FilteringParameters.K0 FilteringParameters.kappaPrime
      ring
    nlinarith
  have hbadtrace : matrixTraceReal d (D.partition none) ≤ FilteringParameters.alpha m lam theta +
      FilteringParameters.C0 lam * Real.sqrt (FilteringParameters.alpha m lam theta) +
      7 * FilteringParameters.gamma m lam theta + 4 * FilteringParameters.a m lam theta := D.bad_trace
  have hbound : (∑ j, hsNorm ((T j).val - (Fin.append U U j).val)^2) ≤
      FilteringParameters.Kb m lam * D.energySum +
      FilteringParameters.Kgamma m lam * FilteringParameters.gamma m lam theta +
      16 * (m : ℝ) * FilteringParameters.alpha m lam theta +
      16 * (m : ℝ) * FilteringParameters.C0 lam * Real.sqrt (FilteringParameters.alpha m lam theta) +
      64 * (m : ℝ) * FilteringParameters.a m lam theta := by
    have he := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hsumξ hK.le)
        (mul_le_mul_of_nonneg_left hbadtrace (by positivity : (0 : ℝ) ≤ 16 * m)))
      (le_refl (128 * (m : ℝ) * D.energySum))
    refine hbudget.trans (he.trans_eq ?_)
    unfold FilteringParameters.Kb FilteringParameters.Kgamma
    ring
  have hreplace := mul_le_mul_of_nonneg_left D.energy (FilteringParameters.Kb_pos (m := m) hl0).le
  have hsum := FilteringParameters.total_edit_budget (m := m) hl0 ht0 ht1
  change FilteringParameters.Kb m lam * D.energySum ≤ _ at hreplace
  linarith

end PolyCounterexample.Spectral
