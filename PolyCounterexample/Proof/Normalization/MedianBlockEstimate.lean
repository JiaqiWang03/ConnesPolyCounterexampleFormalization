module

public import PolyCounterexample.Proof.Normalization.WeightedVariation
public import PolyCounterexample.Proof.Normalization.WeightedMedian
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
open FiniteProbability
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Total variation restricted to edges whose two endpoints lie in the same block. -/
def internalVariation (C : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  ∑ z : Fin n × Fin n, P.edgeWeight z.1 z.2 / 2 *
    (if z.1 ∈ C ∧ z.2 ∈ C then |f z.2 - f z.1| else 0)

def positivePartOn (C : Finset (Fin n)) (f : Fin n → ℝ) (m : ℝ) (i : Fin n) : ℝ :=
  if i ∈ C then max (f i - m) 0 else 0

theorem positivePartOn_l1 (C : Finset (Fin n)) (hC : P.halfSetExpansion C)
    (f : Fin n → ℝ) (m : ℝ)
    (hmedian : μ.setMass (C.filter (fun i => m < f i)) ≤ μ.setMass C / 2) :
    (∑ i, μ.mass i * positivePartOn C f m i) ≤ 36 * P.variation (positivePartOn C f m) := by
  classical
  apply P.l1_bound_of_half_support C hC
  · intro i
    simp only [positivePartOn]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  · intro i hi
    by_contra hn
    simp [positivePartOn, hn] at hi
  · have he : (upperSet (positivePartOn C f m) 0).filter (fun i => 0 < positivePartOn C f m i) =
        C.filter (fun i => m < f i) := by
      apply Finset.ext
      intro i
      constructor
      · intro hi
        have hp := (Finset.mem_filter.mp hi).2
        have hiC : i ∈ C := by
          by_contra hn
          simp [positivePartOn, hn] at hp
        exact Finset.mem_filter.mpr ⟨hiC, by simpa [positivePartOn, hiC] using hp⟩
      · intro hi
        have hiC := (Finset.mem_filter.mp hi).1
        have hp : 0 < positivePartOn C f m i := by
          simpa [positivePartOn, hiC] using (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.le⟩, hp⟩
    rwa [he]

theorem positive_negative_variation (C : Finset (Fin n)) (f : Fin n → ℝ) (m : ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hm : |m| ≤ 1) :
    P.variation (positivePartOn C f m) + P.variation (positivePartOn C (fun i => -f i) (-m)) ≤
      P.internalVariation C f + 2 * P.boundary C := by
  classical
  have hab (x y : ℝ) : |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| = |x - y| := by
    simp only [abs, max_def]
    split_ifs <;> linarith
  have hpoint (i j : Fin n) :
      |positivePartOn C f m j - positivePartOn C f m i| +
        |positivePartOn C (fun i => -f i) (-m) j - positivePartOn C (fun i => -f i) (-m) i| ≤
      (if i ∈ C ∧ j ∈ C then |f j - f i| else 0) +
        2 * (if i ∈ C ∧ j ∉ C then 1 else 0) + 2 * (if j ∈ C ∧ i ∉ C then 1 else 0) := by
    have hiabs : |f i - m| ≤ 2 := by
      exact (abs_sub _ _).trans (by linarith [hf i])
    have hjabs : |f j - m| ≤ 2 := by
      exact (abs_sub _ _).trans (by linarith [hf j])
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · simp only [positivePartOn, hi, hj, ite_true, and_self, not_true_eq_false, and_false, ite_false,
        mul_zero, add_zero, neg_sub_neg]
      have h := hab (f j - m) (f i - m)
      simpa only [neg_sub, sub_sub_sub_cancel_right] using h.le
    · simp only [positivePartOn, hi, hj, ite_true, ite_false, true_and, and_false, not_false_eq_true,
        and_self, mul_one, false_and, mul_zero, zero_add, add_zero, sub_zero, zero_sub, abs_neg]
      have h := hab (f i - m) 0
      norm_num at h
      simpa only [neg_sub_neg, neg_sub] using (h.le.trans hiabs)
    · simp only [positivePartOn, hi, hj, ite_true, ite_false, true_and, and_false, not_false_eq_true,
        and_self, mul_one, false_and, mul_zero, zero_add, add_zero, sub_zero, zero_sub, abs_neg]
      have h := hab (f j - m) 0
      norm_num at h
      simpa only [neg_sub_neg, neg_sub] using (h.le.trans hjabs)
    · simp [positivePartOn, hi, hj]
  calc
    _ = ∑ z : Fin n × Fin n, P.edgeWeight z.1 z.2 / 2 *
        (|positivePartOn C f m z.2 - positivePartOn C f m z.1| +
          |positivePartOn C (fun i => -f i) (-m) z.2 - positivePartOn C (fun i => -f i) (-m) z.1|) := by
      simp only [variation, mul_add, Finset.sum_add_distrib]
    _ ≤ ∑ z : Fin n × Fin n, P.edgeWeight z.1 z.2 / 2 *
        ((if z.1 ∈ C ∧ z.2 ∈ C then |f z.2 - f z.1| else 0) +
          2 * (if z.1 ∈ C ∧ z.2 ∉ C then 1 else 0) + 2 * (if z.2 ∈ C ∧ z.1 ∉ C then 1 else 0)) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hpoint _ _)
        (div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num)))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      change P.internalVariation C f + _ + _ = _
      have he (a : ℝ) (p : Prop) [Decidable p] : a / 2 * (2 * (if p then 1 else 0)) = if p then a else 0 := by
        split_ifs <;> ring
      simp_rw [he]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← P.boundary_eq_sum]
      have hb : (∑ i, ∑ j, if j ∈ C ∧ i ∉ C then P.edgeWeight i j else 0) = P.boundary C := by
        rw [Finset.sum_comm]
        simp_rw [P.edgeWeight_symm]
        exact (P.boundary_eq_sum C).symm
      rw [hb]
      ring

/-- Bound the weighted distance from a block median by internal variation and boundary mass. -/
theorem median_block_l1 (C : Finset (Fin n)) (hC : P.halfSetExpansion C)
    (f : Fin n → ℝ) (m : ℝ) (hf : ∀ i, |f i| ≤ 1) (hm : |m| ≤ 1)
    (hlo : μ.setMass (C.filter (fun i => f i < m)) ≤ μ.setMass C / 2)
    (hhi : μ.setMass (C.filter (fun i => m < f i)) ≤ μ.setMass C / 2) :
    (∑ i ∈ C, μ.mass i * |f i - m|) ≤ 36 * (P.internalVariation C f + 2 * P.boundary C) := by
  classical
  have hp := P.positivePartOn_l1 C hC f m hhi
  have hn := P.positivePartOn_l1 C hC (fun i => -f i) (-m) (by simpa using hlo)
  have he : (∑ i ∈ C, μ.mass i * |f i - m|) =
      (∑ i, μ.mass i * positivePartOn C f m i) +
        (∑ i, μ.mass i * positivePartOn C (fun i => -f i) (-m) i) := by
    rw [← Finset.sum_add_distrib]
    have hx : (∑ i ∈ C, μ.mass i * |f i - m|) =
        ∑ i, if i ∈ C then μ.mass i * |f i - m| else 0 := by simp
    rw [hx]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C
    · simp only [positivePartOn, hi, ite_true, ← mul_add, neg_sub_neg]
      congr 1
      simp only [abs, max_def]
      split_ifs <;> linarith
    · simp [positivePartOn, hi]
  rw [he]
  have hv := P.positive_negative_variation C f m hf hm
  linarith

end PolyCounterexample.FiniteReversibleMarkov
