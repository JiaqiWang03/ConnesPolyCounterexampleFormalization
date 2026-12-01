module

public import PolyCounterexample.Proof.Normalization.MarkovCoarea
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

open scoped BigOperators
variable {n : ℕ} (μ : FiniteProbability n)

theorem setMass_eq_sum (S : Finset (Fin n)) :
    μ.setMass S = ∑ i, if i ∈ S then μ.mass i else 0 := by
  classical
  simp [setMass]

theorem setMass_union_le (S T : Finset (Fin n)) : μ.setMass (S ∪ T) ≤ μ.setMass S + μ.setMass T := by
  classical
  simp only [μ.setMass_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT, (μ.mass_pos i).le]

theorem setMass_le_add_symmDiff (S T : Finset (Fin n)) :
    μ.setMass S ≤ μ.setMass T + μ.setMass (symmDiff S T) := by
  classical
  have hsub : S ⊆ T ∪ symmDiff S T := by
    intro i hi
    by_cases hiT : i ∈ T
    · exact Finset.mem_union_left _ hiT
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hi, hiT⟩))
  exact (μ.setMass_mono hsub).trans (μ.setMass_union_le _ _)

theorem setMass_inter_add_sdiff (R U : Finset (Fin n)) :
    μ.setMass (R ∩ U) + μ.setMass (R \ U) = μ.setMass R := by
  classical
  simp only [μ.setMass_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiR : i ∈ R <;> by_cases hiU : i ∈ U <;> simp [hiR, hiU]

theorem inter_symmDiff_subset {R S U : Finset (Fin n)} (hS : S ⊆ R) :
    symmDiff (R ∩ U) S ⊆ symmDiff U S := by
  intro i hi
  rcases Finset.mem_symmDiff.mp hi with ⟨hiRU, hiS⟩ | ⟨hiS, hiRU⟩
  · exact Finset.mem_symmDiff.mpr (Or.inl ⟨(Finset.mem_inter.mp hiRU).2, hiS⟩)
  · exact Finset.mem_symmDiff.mpr (Or.inr ⟨hiS, fun hiU => hiRU (Finset.mem_inter.mpr ⟨hS hiS, hiU⟩)⟩)

theorem cut_inter_mass_bounds {R S U : Finset (Fin n)} (hS : S ⊆ R)
    (hclose : μ.setMass (symmDiff U S) ≤ μ.setMass S / 4) :
    (3/4:ℝ) * μ.setMass S ≤ μ.setMass (R ∩ U) ∧
      μ.setMass (R ∩ U) ≤ (5/4:ℝ) * μ.setMass S ∧
      μ.setMass U ≤ (5/3:ℝ) * μ.setMass (R ∩ U) := by
  have hC := (μ.setMass_mono (inter_symmDiff_subset hS)).trans hclose
  have h₁ := μ.setMass_le_add_symmDiff S (R ∩ U)
  rw [symmDiff_comm S] at h₁
  have h₂ := μ.setMass_le_add_symmDiff (R ∩ U) S
  have h₃ := μ.setMass_le_add_symmDiff U S
  constructor
  · linarith
  constructor <;> linarith

end PolyCounterexample.FiniteProbability

namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem boundary_eq_sum (S : Finset (Fin n)) :
    P.boundary S = ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then P.edgeWeight i j else 0 := by
  classical
  calc
    _ = ∑ i, if i ∈ S then (∑ j ∈ Sᶜ, P.edgeWeight i j) else 0 := by simp [boundary]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi, ← Finset.mem_compl]

theorem boundary_compl (S : Finset (Fin n)) : P.boundary Sᶜ = P.boundary S := by
  classical
  simp only [P.boundary_eq_sum, Finset.mem_compl, not_not]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [P.edgeWeight_symm j i]
  congr 1
  exact propext and_comm

theorem boundary_split_le (R U : Finset (Fin n)) :
    P.boundary (R ∩ U) + P.boundary (R \ U) ≤ P.boundary R + 2 * P.boundary U := by
  classical
  rw [show 2 * P.boundary U = P.boundary U + P.boundary Uᶜ by rw [P.boundary_compl]; ring]
  simp only [P.boundary_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hiR : i ∈ R <;> by_cases hiU : i ∈ U <;>
    by_cases hjR : j ∈ R <;> by_cases hjU : j ∈ U <;>
    simp [hiR, hiU, hjR, hjU, P.edgeWeight_nonneg]

/-- Regularize a sparse set to a nearby cut with boundary comparable to its own mass. -/
theorem exists_regularized_cut (hP : P.positive) {S : Finset (Fin n)} {ρ : ℝ}
    (hρ : 0 < ρ) (hsparse : P.boundary S < μ.setMass S / 36)
    (hgood : μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) ≤
      (ρ^2 / 64) * Real.sqrt (μ.setMass S)) :
    ∃ U : Finset (Fin n), μ.setMass (symmDiff U S) ≤ μ.setMass S / 4 ∧
      P.boundary U ≤ ρ * μ.setMass U := by
  obtain ⟨U, hclose, hb⟩ := P.exists_smoothed_cut hP S (by positivity : 0 ≤ ρ^2 / 64) hgood
  have hd : μ.setMass (symmDiff U S) ≤ μ.setMass S / 4 := by linarith
  have hsqrt : Real.sqrt (ρ^2 / 64) = ρ / 8 := by
    rw [Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    norm_num
  rw [hsqrt] at hb
  have hm := μ.setMass_le_add_symmDiff S U
  rw [symmDiff_comm S U] at hm
  refine ⟨U, hd, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (3/4:ℝ) * μ.setMass S ≤ μ.setMass U) hρ.le
  nlinarith

end PolyCounterexample.FiniteReversibleMarkov
