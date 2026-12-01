module

public import PolyCounterexample.Proof.Certificates.IntegerData.Grouping
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PolyCounterexample.Spectral

open Certificate.IntegerData
open scoped BigOperators

/-- Flatten a pair of basis indices using radix `121`. -/
def pairIndex (i j : Fin 121) : Fin 14641 := ⟨i.val * 121 + j.val, by omega⟩

theorem sum_pairIndex {A : Type*} [AddCommMonoid A] (f : Fin 14641 → A) :
    (∑ i : Fin 121, ∑ j : Fin 121, f (pairIndex i j)) = ∑ k, f k := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv finProdFinEquiv
  intro ij
  congr 1
  apply Fin.ext
  simp [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Regroup the normalized pair coefficients according to their product classes. -/
theorem normalized_grouping (a : ℕ → ℝ) :
    (∑ k : Fin 14641, normalizedDifferenceCoefficient k * a (productClasses.get k.val)) =
      ∑ c : Fin 5455, residualCoefficient c * a c.val := by
  have h := grouping_weighted_sum (fun c => a c / residualDenominator)
  simp only [normalizedDifferenceCoefficient, residualCoefficient,
    div_mul_eq_mul_div, mul_div_assoc]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (differenceCoefficient k : ℝ) * (a (productClasses.get k) / residualDenominator)) 14641,
    Fin.sum_univ_eq_sum_range
    (fun c => (residualNumerators.get c : ℝ) * (a c / residualDenominator)) 5455]
  exact h

theorem weighted_sum_error {ι : Type*} [Fintype ι]
    (c a b : ι → ℝ) (η : ℝ) (h : ∀ i, |a i - b i| ≤ η) :
    (∑ i, c i * b i) - (∑ i, |c i|) * η ≤ ∑ i, c i * a i := by
  have hterm (i : ι) : c i * b i - |c i| * η ≤ c i * a i := by
    have hb : |c i * (a i - b i)| ≤ |c i| * η := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    have hn := (abs_le.mp hb).1
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simpa only [Finset.sum_sub_distrib, Finset.sum_mul] using hs

/-- The weighted-sum error bound with a separate tolerance at each index. -/
theorem weighted_sum_error_variable {ι : Type*} [Fintype ι]
    (c a b e : ι → ℝ) (h : ∀ i, |a i - b i| ≤ e i) :
    (∑ i, c i * b i) - (∑ i, |c i| * e i) ≤ ∑ i, c i * a i := by
  have hterm (i : ι) : c i * b i - |c i| * e i ≤ c i * a i := by
    have hb : |c i * (a i - b i)| ≤ |c i| * e i := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    have hn := (abs_le.mp hb).1
    nlinarith
  simpa only [Finset.sum_sub_distrib] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)

end PolyCounterexample.Spectral
