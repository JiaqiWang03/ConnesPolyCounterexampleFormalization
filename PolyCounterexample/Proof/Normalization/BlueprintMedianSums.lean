module

public import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint

/-- On a common central atom the two bounded transforms use the same denominator shift. -/
theorem median_difference_eq (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    y / (y + t) - x / (x + t) =
      y / (y + t) * (1 - x / (x + t)) * (1 - x / y) := by
  field_simp [ne_of_gt hy, ne_of_gt (add_pos hx ht), ne_of_gt (add_pos hy ht)]
  ring

/-- The pointwise estimate from the overlap coefficient, including atoms of weight zero. -/
theorem median_weighted_positive_part (x y t w c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hw : 0 ≤ w)
    (hcx : c ≤ w * x) (hcy : c ≤ w * y) :
    w * max (y / (y + t) - x / (x + t)) 0 ≤ w - c / y := by
  have hx' : 0 ≤ 1 - x / (x + t) := by
    have := (div_le_one (add_pos hx ht)).2 (by linarith : x ≤ x + t)
    linarith
  have ha : 0 ≤ y / (y + t) * (1 - x / (x + t)) := by positivity
  have hb : y / (y + t) * (1 - x / (x + t)) ≤ 1 := by
    apply mul_le_one₀
    · exact (div_le_one (add_pos hy ht)).2 (by linarith)
    · exact hx'
    · have : 0 ≤ x / (x + t) := by positivity
      linarith
  rw [median_difference_eq x y t hx hy ht]
  by_cases h : 0 ≤ 1 - x / y
  · rw [max_eq_left (mul_nonneg ha h)]
    calc
      _ ≤ w * (1 - x / y) := mul_le_mul_of_nonneg_left (by
        simpa using mul_le_mul_of_nonneg_right hb h) hw
      _ ≤ w - c / y := by
        have := div_le_div_of_nonneg_right hcx hy.le
        rw [mul_div_assoc] at this
        linarith
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)), mul_zero]
    exact sub_nonneg.mpr ((div_le_iff₀ hy).2 hcy)

/-- Cancellation of the signed first moment turns the one-sided defect into the sharp
factor two in the squared norm. The index can be the product of the two atom sets. -/
theorem median_weighted_square {ι : Type*} [Fintype ι] (w δ : ι → ℝ) (ν : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, |δ i| ≤ 1)
    (hmean : ∑ i, w i * δ i = 0)
    (hpos : ∑ i, w i * max (δ i) 0 ≤ ν^2) :
    ∑ i, w i * (δ i)^2 ≤ 2 * ν^2 := by
  have hterm (i : ι) : w i * (δ i)^2 ≤ 2 * (w i * max (δ i) 0) - w i * δ i := by
    have habs : (δ i)^2 ≤ |δ i| := by
      calc
        _ = |δ i| * |δ i| := by rw [← sq_abs]; ring
        _ ≤ |δ i| := by simpa using mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg (δ i))
    have h := mul_le_mul_of_nonneg_left habs (hw i)
    by_cases hs : 0 ≤ δ i
    · rw [max_eq_left hs]; rw [abs_of_nonneg hs] at h; linarith
    · rw [max_eq_right (le_of_not_ge hs)]; rw [abs_of_neg (lt_of_not_ge hs)] at h; linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, sub_zero] at hs
  linarith

/-- The relative drop above a median is controlled by the centered bounded transform. -/
theorem median_drop (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    max (1 - t / x) 0 ≤ 4 * |x / (x + t) - 1 / 2| := by
  by_cases h : t ≤ x
  · have h' := (div_le_one hx).2 h
    rw [max_eq_left (sub_nonneg.mpr h'), abs_of_nonneg]
    · field_simp [ne_of_gt hx, ne_of_gt (add_pos hx ht)]
      nlinarith [sq_nonneg (x - t), mul_nonneg (sub_nonneg.mpr h) (add_pos hx ht).le]
    · apply sub_nonneg.mpr
      apply (le_div_iff₀ (add_pos hx ht)).2
      linarith
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div hx).2 (le_of_not_ge h)))]
    positivity

/-- The reverse orientation in the overlap argument has coefficient four on each atom. -/
theorem median_reverse_ratio (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    max (1 - y / x) 0 ≤ 4 * (|x / (x + t) - 1 / 2| + |y / (y + t) - 1 / 2|) := by
  have hsum : max (1 - y / x) 0 ≤ max (1 - t / x) 0 + max (1 - y / t) 0 := by
    apply max_le
    · by_cases h : t ≤ x
      · have h' := (div_le_one hx).2 h
        have he : 1 - y / x = (1 - t / x) + (t / x) * (1 - y / t) := by
          field_simp; ring
        rw [he]
        apply add_le_add (le_max_left _ _)
        calc
          _ ≤ t / x * max (1 - y / t) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h' (le_max_right (1 - y / t) 0)
      · have hh := div_le_div_of_nonneg_left hy.le hx (le_of_not_ge h)
        linarith [le_max_right (1-t/x) 0, le_max_left (1-y/t) 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have h := median_drop t y ht hy
  have he : t / (t + y) - 1 / 2 = -(y / (y + t) - 1 / 2) := by
    rw [add_comm t y]
    field_simp [ne_of_gt (add_pos hy ht)]; ring
  rw [he, abs_neg] at h
  linarith [median_drop x t hx ht]

/-- Switching the two overlap denominators costs at most the weighted median deviations. -/
theorem median_reverse_defect (x y t w c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hcy : c ≤ w * y) :
    w - c / x ≤ w - c / y +
      4 * w * (|x / (x + t) - 1 / 2| + |y / (y + t) - 1 / 2|) := by
  have hfactor : c / y - c / x = c / y * (1 - y / x) := by
    field_simp
  have hdiff : c / y - c / x ≤ w * max (1 - y / x) 0 := by
    rw [hfactor]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hc hy.le)).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).2 hcy) (le_max_right _ _))
  have hratio := mul_le_mul_of_nonneg_left (median_reverse_ratio x y t hx hy ht) hw
  linarith only [hdiff, hratio]

/-- Sum the reverse defect comparison over the overlapping block pairs. -/
theorem median_reverse_sum {ι : Type*} [Fintype ι]
    (w c x y t : ι → ℝ) (ν D : ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ht : ∀ i, 0 < t i)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hcy : ∀ i, c i ≤ w i * y i)
    (hforward : ∑ i, (w i - c i / y i) ≤ ν ^ 2)
    (hcenter : ∑ i, w i * (|x i / (x i + t i) - 1 / 2| +
      |y i / (y i + t i) - 1 / 2|) ≤ 2 * D) :
    ∑ i, (w i - c i / x i) ≤ ν ^ 2 + 8 * D := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    median_reverse_defect (x i) (y i) (t i) (w i) (c i)
      (hx i) (hy i) (ht i) (hw i) (hc i) (hcy i)
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h
  linarith

/-- The sharp forward square estimate from the shared overlap coefficients. -/
theorem median_forward_sum {ι : Type*} [Fintype ι]
    (w c x y t : ι → ℝ) (ν : ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ht : ∀ i, 0 < t i)
    (hw : ∀ i, 0 ≤ w i) (hcx : ∀ i, c i ≤ w i * x i) (hcy : ∀ i, c i ≤ w i * y i)
    (hmean : ∑ i, w i * (y i / (y i + t i) - x i / (x i + t i)) = 0)
    (hforward : ∑ i, (w i - c i / y i) ≤ ν ^ 2) :
    ∑ i, w i * (y i / (y i + t i) - x i / (x i + t i)) ^ 2 ≤ 2 * ν ^ 2 := by
  apply median_weighted_square _ _ _ hw _ hmean
  · exact (Finset.sum_le_sum fun i _ =>
      median_weighted_positive_part _ _ _ _ _ (hx i) (hy i) (ht i)
        (hw i) (hcx i) (hcy i)).trans hforward
  · intro i
    have hb (a : ℝ) (ha : 0 < a) : 0 ≤ a / (a + t i) ∧ a / (a + t i) ≤ 1 :=
      ⟨div_nonneg ha.le (add_pos ha (ht i)).le,
       (div_le_one (add_pos ha (ht i))).2 (le_add_of_nonneg_right (ht i).le)⟩
    rw [abs_le]
    constructor <;> linarith [hb (x i) (hx i), hb (y i) (hy i)]

end PolyCounterexample.Blueprint
