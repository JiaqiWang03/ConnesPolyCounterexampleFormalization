module

public import PolyCounterexample.Proof.Normalization.AtomPartition
public import PolyCounterexample.Proof.Normalization.MedianBlockEstimate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem internalVariation_nonneg (C : Finset (Fin n)) (f : Fin n → ℝ) :
    0 ≤ P.internalVariation C f := by
  apply Finset.sum_nonneg
  intro z _
  apply mul_nonneg (div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num))
  split_ifs <;> positivity

theorem sum_internalVariation_le (π : FiniteAtomPartition n) (f : Fin n → ℝ) :
    (∑ C ∈ π.blocks, P.internalVariation C f) ≤ P.variation f := by
  classical
  unfold internalVariation variation
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num))
  rw [Finset.sum_eq_single (π.blockOf z.1)]
  · split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  · intro C hC hne
    have hi : z.1 ∉ C := fun hi => hne (π.blockOf_eq hC hi).symm
    simp [hi]
  · exact fun h => False.elim (h (π.blockOf_mem z.1))

theorem exists_partition_medians (π : FiniteAtomPartition n) (B : Finset (Fin n))
    (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ∃ m : Finset (Fin n) → ℝ, (∀ C, |m C| ≤ 1) ∧ m B = 0 ∧
      ∀ C ∈ π.blocks, C ≠ B →
        μ.setMass (C.filter (fun i => f i < m C)) ≤ μ.setMass C / 2 ∧
        μ.setMass (C.filter (fun i => m C < f i)) ≤ μ.setMass C / 2 := by
  classical
  have hchoice (C : Finset (Fin n)) : ∃ m : ℝ, |m| ≤ 1 ∧ (C = B → m = 0) ∧
      (C ∈ π.blocks → C ≠ B →
        μ.setMass (C.filter (fun i => f i < m)) ≤ μ.setMass C / 2 ∧
        μ.setMass (C.filter (fun i => m < f i)) ≤ μ.setMass C / 2) := by
    by_cases hCB : C = B
    · exact ⟨0, by norm_num, fun _ => rfl, fun _ hne => False.elim (hne hCB)⟩
    by_cases hC : C ∈ π.blocks
    · obtain ⟨i, hi, hlo, hhi⟩ := μ.exists_weighted_median C (π.nonempty C hC) f
      exact ⟨f i, hf i, fun h => False.elim (hCB h), fun _ _ => ⟨hlo, hhi⟩⟩
    · exact ⟨0, by norm_num, fun _ => rfl, fun h => False.elim (hC h)⟩
  choose m hm using hchoice
  exact ⟨m, fun C => (hm C).1, (hm B).2.1 rfl, fun C => (hm C).2.2⟩

/-- Approximate a bounded function by a block-constant function using a median on each block. -/
theorem median_partition_normSq (π : FiniteAtomPartition n) (B : Finset (Fin n))
    (hexp : ∀ C ∈ π.blocks, C ≠ B → P.halfSetExpansion C)
    (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ∃ g : Fin n → ℝ, (∀ i, |g i| ≤ 1) ∧
      μ.partitionAverage π.setoid (fun i => (g i : ℂ)) = (fun i => (g i : ℂ)) ∧
      μ.normSq ((fun i => (f i : ℂ)) - (fun i => (g i : ℂ))) ≤
        2 * μ.setMass B + 72 * P.variation f + 144 * ∑ C ∈ π.blocks, P.boundary C := by
  classical
  obtain ⟨m, hm, hmB, hmedian⟩ := exists_partition_medians (μ := μ) π B f hf
  let g : Fin n → ℝ := fun i => m (π.blockOf i)
  have hg : ∀ i, |g i| ≤ 1 := fun i => hm _
  have hblock (C : Finset (Fin n)) (hC : C ∈ π.blocks) :
      (∑ i ∈ C, μ.mass i * |f i - g i|) ≤
        (if C = B then μ.setMass B else 0) + 36 * P.internalVariation C f + 72 * P.boundary C := by
    have he : (∑ i ∈ C, μ.mass i * |f i - g i|) = ∑ i ∈ C, μ.mass i * |f i - m C| := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [g]
      rw [π.blockOf_eq hC hi]
    rw [he]
    by_cases hCB : C = B
    · subst C
      rw [hmB, if_pos rfl]
      have hsum : (∑ i ∈ B, μ.mass i * |f i - 0|) ≤ μ.setMass B := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sub_zero, mul_one] using mul_le_mul_of_nonneg_left (hf i) (μ.mass_pos i).le
      linarith [P.internalVariation_nonneg B f, P.boundary_nonneg B]
    · rw [if_neg hCB, zero_add]
      have hb := P.median_block_l1 C (hexp C hC hCB) f (m C) hf (hm C)
        (hmedian C hC hCB).1 (hmedian C hC hCB).2
      linarith
  have hL1 : (∑ i, μ.mass i * |f i - g i|) ≤
      μ.setMass B + 36 * P.variation f + 72 * ∑ C ∈ π.blocks, P.boundary C := by
    rw [← π.sum_blocks]
    have hb := Finset.sum_le_sum (fun C hC => hblock C hC)
    have hmass : (∑ C ∈ π.blocks, if C = B then μ.setMass B else 0) ≤ μ.setMass B := by
      by_cases hB : B ∈ π.blocks <;> simp [hB, μ.setMass_nonneg B]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
    have hv := P.sum_internalVariation_le π f
    linarith
  refine ⟨g, hg, π.block_constant_average μ (fun C => (m C : ℂ)), ?_⟩
  have hsq : μ.normSq ((fun i => (f i : ℂ)) - (fun i => (g i : ℂ))) ≤
      2 * ∑ i, μ.mass i * |f i - g i| := by
    simp only [FiniteProbability.normSq, Pi.sub_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hdiff : |f i - g i| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i, hg i])
    have hsq := mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (f i - g i)] :
      |f i - g i|^2 ≤ 2 * |f i - g i|) (μ.mass_pos i).le
    nlinarith
  linarith

/-- Combine the median approximation with the best-approximation property of partition averaging. -/
theorem partition_real_residual_normSq (π : FiniteAtomPartition n) (B : Finset (Fin n))
    (hexp : ∀ C ∈ π.blocks, C ≠ B → P.halfSetExpansion C)
    (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    μ.normSq ((fun i => (f i : ℂ)) - μ.partitionAverage π.setoid (fun i => (f i : ℂ))) ≤
      2 * μ.setMass B + 72 * Real.sqrt (P.energy (fun i => (f i : ℂ)) / 2) +
        144 * ∑ C ∈ π.blocks, P.boundary C := by
  obtain ⟨g, hg, hfix, hbound⟩ := P.median_partition_normSq π B hexp f hf
  have hbest := μ.partition_residual_best π.setoid (fun i => (f i : ℂ)) (fun i => (g i : ℂ)) hfix
  have hsq := (sq_le_sq₀ (μ.norm_nonneg _) (μ.norm_nonneg _)).mpr hbest
  simp only [μ.norm_sq] at hsq
  have hv := P.variation_le_energy f
  linarith

end PolyCounterexample.FiniteReversibleMarkov
