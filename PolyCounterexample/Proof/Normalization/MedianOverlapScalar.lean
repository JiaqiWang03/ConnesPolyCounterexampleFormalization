module

public import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Normalization

/-- The difference of the two median transforms on a common central atom. -/
theorem median_difference_eq (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    y / (y + t) - x / (x + t) =
      y / (y + t) * (1 - x / (x + t)) * (1 - x / y) := by
  field_simp [ne_of_gt hy, ne_of_gt (add_pos hx ht), ne_of_gt (add_pos hy ht)]
  ring

/-- The positive part of the median difference is bounded by the relative scale defect. -/
theorem median_difference_positive_part (x y t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    max (y / (y + t) - x / (x + t)) 0 ≤ max (1 - x / y) 0 := by
  have hx' : 0 ≤ 1 - x / (x + t) := by
    have := (div_le_one (add_pos hx ht)).2 (by linarith : x ≤ x + t)
    linarith
  have ha : 0 ≤ y / (y + t) * (1 - x / (x + t)) := by positivity
  have ha_le : y / (y + t) * (1 - x / (x + t)) ≤ 1 := by
    calc
      _ ≤ 1 * (1 - x / (x + t)) := mul_le_mul_of_nonneg_right
        ((div_le_one (add_pos hy ht)).2 (by linarith)) hx'
      _ ≤ 1 := by
        simp only [one_mul]
        have : 0 ≤ x / (x + t) := by positivity
        linarith
  rw [median_difference_eq x y t hx hy ht]
  by_cases h : 0 ≤ 1 - x / y
  · rw [max_eq_left (mul_nonneg ha h), max_eq_left h]
    simpa using mul_le_mul_of_nonneg_right ha_le h
  · have h' : 1 - x / y ≤ 0 := le_of_not_ge h
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha h'), max_eq_right h']

/-- Cancellation of the signed first moment turns the one-sided defect into the factor two
in the weighted square estimate. -/
theorem median_weighted_square {ι : Type*} [Fintype ι] (w δ : ι → ℝ) (ν : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, |δ i| ≤ 1)
    (hmean : ∑ i, w i * δ i = 0)
    (hpos : ∑ i, w i * max (δ i) 0 ≤ ν ^ 2) :
    ∑ i, w i * (δ i) ^ 2 ≤ 2 * ν ^ 2 := by
  have hterm (i : ι) : w i * (δ i) ^ 2 ≤ 2 * (w i * max (δ i) 0) - w i * δ i := by
    have habs : (δ i) ^ 2 ≤ |δ i| := by
      calc
        _ = |δ i| * |δ i| := by rw [← sq_abs]; ring
        _ ≤ |δ i| := by
          simpa using mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg (δ i))
    have h := mul_le_mul_of_nonneg_left habs (hw i)
    by_cases hs : 0 ≤ δ i
    · rw [max_eq_left hs]
      rw [abs_of_nonneg hs] at h
      linarith
    · rw [max_eq_right (le_of_not_ge hs)]
      rw [abs_of_neg (lt_of_not_ge hs)] at h
      linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, sub_zero] at hs
  linarith

end PolyCounterexample.Normalization
