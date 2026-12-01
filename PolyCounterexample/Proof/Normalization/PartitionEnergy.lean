module

public import PolyCounterexample.Proof.Normalization.MarkovPartitionNorms
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem block_constant_energy_le (π : FiniteAtomPartition n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1)
    (hconstant : ∀ C ∈ π.blocks, ∀ i ∈ C, ∀ j ∈ C, x i = x j) :
    P.energy x ≤ 2 * ∑ C ∈ π.blocks, P.boundary C := by
  classical
  have hrow (C : Finset (Fin n)) (hC : C ∈ π.blocks) (i : Fin n) (hi : i ∈ C) :
      (∑ j, P.edgeWeight i j * ‖x i - x j‖^2) ≤ 4 * ∑ j ∈ Cᶜ, P.edgeWeight i j := by
    calc
      _ ≤ ∑ j, if j ∈ Cᶜ then 4 * P.edgeWeight i j else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ C
        · simp [hj, hconstant C hC i hi j hj]
        · have hd : ‖x i - x j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hx i, hx j])
          have hsq : ‖x i - x j‖^2 ≤ 4 := by nlinarith [norm_nonneg (x i - x j)]
          simp only [Finset.mem_compl, hj, not_false_eq_true, ite_true]
          nlinarith [mul_le_mul_of_nonneg_left hsq (P.edgeWeight_nonneg i j)]
      _ = _ := by simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have htotal : (∑ i, ∑ j, P.edgeWeight i j * ‖x i - x j‖^2) ≤
      4 * ∑ C ∈ π.blocks, P.boundary C := by
    rw [← π.sum_blocks]
    simp only [boundary, Finset.mul_sum]
    exact Finset.sum_le_sum (fun C hC => Finset.sum_le_sum (fun i hi => by
      simpa only [Finset.mul_sum] using hrow C hC i hi))
  unfold energy
  linarith

/-- Bound the energy of a partition average by twice the total block boundary. -/
theorem partitionAverage_energy_le (π : FiniteAtomPartition n) (f : Fin n → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    P.energy (μ.partitionAverage π.setoid f) ≤ 2 * ∑ C ∈ π.blocks, P.boundary C := by
  apply P.block_constant_energy_le π _ (μ.partitionAverage_sup_le π.setoid f hf)
  intro C hC i hi j hj
  apply μ.partitionAverage_class
  change π.blockOf i = π.blockOf j
  rw [π.blockOf_eq hC hi, π.blockOf_eq hC hj]

theorem partition_invariance_norm (hP : P.positive) (π : FiniteAtomPartition n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hboundary : (∑ C ∈ π.blocks, P.boundary C) ≤ 6 * ρ)
    (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    μ.norm (μ.partitionAverage π.setoid f - P.action (μ.partitionAverage π.setoid f)) ≤ 4 * Real.sqrt ρ := by
  have he := P.partitionAverage_energy_le π f hf
  have hr := P.action_sub_normSq_le_energy hP (μ.partitionAverage π.setoid f)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs := Real.sq_sqrt hρ
  nlinarith

end PolyCounterexample.FiniteReversibleMarkov
