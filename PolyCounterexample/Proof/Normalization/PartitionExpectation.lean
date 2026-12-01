module

public import PolyCounterexample.Proof.Normalization.PositiveMarkov
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

open scoped BigOperators ComplexConjugate
variable {n : ℕ} (μ : FiniteProbability n) (s : Setoid (Fin n))

theorem partitionClass_eq {i j : Fin n} (h : s.r i j) : partitionClass s i = partitionClass s j := by
  classical
  ext k
  simp only [partitionClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => s.trans (s.symm h) hk, fun hk => s.trans h hk⟩

theorem partitionAverage_class {i j : Fin n} (h : s.r i j) (f : Fin n → ℂ) :
    μ.partitionAverage s f i = μ.partitionAverage s f j := by
  simp only [partitionAverage, partitionClass_eq s h]

theorem partitionAverage_fixed (f : Fin n → ℂ) (hf : ∀ i j, s.r i j → f i = f j) :
    μ.partitionAverage s f = f := by
  classical
  funext i
  unfold partitionAverage
  have he : (∑ j ∈ partitionClass s i, (μ.mass j : ℂ) * f j) =
      (μ.setMass (partitionClass s i) : ℂ) * f i := by
    simp only [setMass, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hf i j (Finset.mem_filter.mp hj).2]
  rw [he, inv_mul_cancel_left₀]
  exact_mod_cast (μ.partition_class_mass_pos s i).ne'

theorem partitionAverage_idempotent (f : Fin n → ℂ) :
    μ.partitionAverage s (μ.partitionAverage s f) = μ.partitionAverage s f :=
  μ.partitionAverage_fixed s _ (fun i j h => μ.partitionAverage_class s h f)

/-- Realize conditional expectation on partition classes as a reversible Markov kernel. -/
def partitionMarkov : FiniteReversibleMarkov μ := by
  classical
  exact {
  kernel i j := if s.r i j then μ.mass j / μ.setMass (partitionClass s i) else 0
  nonneg i j := by
    split_ifs
    · exact div_nonneg (μ.mass_pos j).le (μ.setMass_nonneg _)
    · exact le_rfl
  row_sum i := by
    classical
    have he : (∑ j, if s.r i j then μ.mass j / μ.setMass (partitionClass s i) else 0) =
        μ.setMass (partitionClass s i) / μ.setMass (partitionClass s i) := by
      simp only [setMass, partitionClass, Finset.sum_filter, ite_div, zero_div, Finset.sum_div]
    rw [he, div_self (μ.partition_class_mass_pos s i).ne']
  balance i j := by
    by_cases h : s.r i j
    · have h' := s.symm h
      rw [ite_eq_left h, ite_eq_left h', partitionClass_eq s h]
      ring
    · have h' : ¬s.r j i := fun hji => h (s.symm hji)
      simp [h, h']
  }

theorem partitionMarkov_action (f : Fin n → ℂ) : (μ.partitionMarkov s).action f = μ.partitionAverage s f := by
  classical
  funext i
  change (∑ j, (↑(if s.r i j then μ.mass j / μ.setMass (partitionClass s i) else 0) : ℂ) * f j) = _
  unfold partitionAverage
  simp only [partitionClass, Finset.sum_filter, Finset.mul_sum, apply_ite, Complex.ofReal_div,
    Complex.ofReal_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem partitionAverage_norm_le (f : Fin n → ℂ) : μ.norm (μ.partitionAverage s f) ≤ μ.norm f := by
  simpa only [μ.partitionMarkov_action] using (μ.partitionMarkov s).weighted_norm_contract f

theorem partitionAverage_sup_le (f : Fin n → ℂ) {c : ℝ} (hf : ∀ i, ‖f i‖ ≤ c) :
    ∀ i, ‖μ.partitionAverage s f i‖ ≤ c := by
  simpa only [μ.partitionMarkov_action] using (μ.partitionMarkov s).preserves_contractions f hf

theorem partitionAverage_self_adjoint (f g : Fin n → ℂ) :
    μ.pairing (μ.partitionAverage s f) g = μ.pairing f (μ.partitionAverage s g) := by
  simpa only [μ.partitionMarkov_action] using (μ.partitionMarkov s).self_adjoint f g

theorem partitionAverage_pairing (f : Fin n → ℂ) :
    (μ.pairing f (μ.partitionAverage s f)).re = μ.normSq (μ.partitionAverage s f) := by
  rw [← μ.partitionAverage_idempotent s f, ← μ.partitionAverage_self_adjoint,
    μ.partitionAverage_idempotent, μ.pairing_self]

theorem partitionAverage_positive : (μ.partitionMarkov s).positive := by
  intro f
  rw [μ.partitionMarkov_action, μ.partitionAverage_pairing]
  exact μ.normSq_nonneg _

theorem partition_residual_normSq (f : Fin n → ℂ) :
    μ.normSq (f - μ.partitionAverage s f) = μ.normSq f - μ.normSq (μ.partitionAverage s f) := by
  rw [μ.normSq_sub, μ.partitionAverage_pairing]
  ring

theorem partition_residual_contract (f : Fin n → ℂ) : μ.norm (f - μ.partitionAverage s f) ≤ μ.norm f := by
  apply Real.sqrt_le_sqrt
  rw [μ.partition_residual_normSq]
  exact sub_le_self _ (μ.normSq_nonneg _)

theorem partitionAverage_linear : μ.partitionAverage s = (μ.partitionMarkov s).action := by
  funext f
  exact (μ.partitionMarkov_action s f).symm

/-- Partition averaging gives the best residual among all partition-fixed functions. -/
theorem partition_residual_best (f g : Fin n → ℂ) (hg : μ.partitionAverage s g = g) :
    μ.norm (f - μ.partitionAverage s f) ≤ μ.norm (f - g) := by
  have h := μ.partition_residual_contract s (f - g)
  have he : μ.partitionAverage s (f - g) = μ.partitionAverage s f - g := by
    rw [μ.partitionAverage_linear, map_sub, μ.partitionMarkov_action, μ.partitionMarkov_action, hg]
  rw [he] at h
  have he' : f - g - (μ.partitionAverage s f - g) = f - μ.partitionAverage s f := by abel
  rwa [he'] at h

end PolyCounterexample.FiniteProbability
