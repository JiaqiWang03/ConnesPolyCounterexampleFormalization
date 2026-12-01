module

public import PolyCounterexample.Proof.Rigidity.ScalarRootRounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

/-- Choose a nearest `n`th root of unity, with a default away from the unit circle. -/
def circleRootChoice (n : ℕ) (z : ℂ) : ℂ :=
  if h : 1 ≤ n ∧ ‖z‖ = 1 then (exists_circle_root_approx n h.1 z h.2).choose else 1

/-- The chosen root is unimodular, has order dividing `n`, and satisfies the residual bound. -/
theorem circleRootChoice_spec (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ = 1) :
    circleRootChoice n z ^ n = 1 ∧ ‖circleRootChoice n z‖ = 1 ∧
      ‖z-circleRootChoice n z‖ ≤ ‖z^n-1‖ := by
  have hh : 1 ≤ n ∧ ‖z‖ = 1 := ⟨hn,hz⟩
  simp only [circleRootChoice, dite_eq_left hh]
  exact (exists_circle_root_approx n hn z hz).choose_spec

/-- At -1, cubic rounding selects +1; sixth-order rounding preserves -1. -/
def equivariantRoot (n : ℕ) (z : ℂ) : ℂ :=
  if z.im = 0 then (if n = 6 ∧ z.re < 0 then -1 else 1)
  else if z.im < 0 then star (circleRootChoice n (star z)) else circleRootChoice n z

/-- Equivariant root rounding commutes with complex conjugation. -/
theorem equivariantRoot_star (n : ℕ) (z : ℂ) :
    equivariantRoot n (star z) = star (equivariantRoot n z) := by
  by_cases hi : z.im = 0
  · simp only [equivariantRoot, Complex.star_def, Complex.conj_im, neg_eq_zero, hi,
      ite_true, Complex.conj_re]
    split_ifs <;> simp
  · by_cases hs : z.im < 0
    · have hpos : ¬ -z.im < 0 := by linarith
      simp [equivariantRoot, Complex.star_def, hi, hs, hpos]
    · have hneg : -z.im < 0 := by
        have hp : 0 < z.im := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hi)
        linarith
      simp [equivariantRoot, Complex.star_def, hi, hs, hneg]

/-- A real number on the complex unit circle is either `1` or `-1`. -/
theorem real_circle_eq_one_or_neg_one (z : ℂ) (hz : ‖z‖ = 1) (hi : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hi]
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hz
  have hs : z.re^2 = 1^2 := by nlinarith [sq_abs z.re]
  have hr := (sq_eq_sq_iff_eq_or_eq_neg).mp hs
  rcases hr with hr | hr
  · left; rw [he, hr]; rfl
  · right; rw [he, hr]; push_cast; rfl

/-- Equivariant rounding retains the root, norm, and residual properties for orders three and six. -/
theorem equivariantRoot_spec (n : ℕ) (hn : n = 3 ∨ n = 6) (z : ℂ) (hz : ‖z‖ = 1) :
    equivariantRoot n z ^ n = 1 ∧ ‖equivariantRoot n z‖ = 1 ∧
      ‖z-equivariantRoot n z‖ ≤ ‖z^n-1‖ := by
  have hnpos : 1 ≤ n := by omega
  by_cases hi : z.im = 0
  · rcases real_circle_eq_one_or_neg_one z hz hi with rfl | rfl
    · norm_num [equivariantRoot]
    · rcases hn with rfl | rfl <;> norm_num [equivariantRoot]
  · by_cases hs : z.im < 0
    · have he := circleRootChoice_spec n hnpos (star z) (by simpa using hz)
      simp only [equivariantRoot, ite_eq_right hi, ite_eq_left hs]
      refine ⟨?_, ?_, ?_⟩
      · rw [← star_pow, he.1, star_one]
      · simpa only [norm_star] using he.2.1
      · have hb := he.2.2
        have hleft : ‖star z-circleRootChoice n (star z)‖ = ‖z-star (circleRootChoice n (star z))‖ := by
          rw [← norm_star (star z-circleRootChoice n (star z)), star_sub, star_star]
        have hright : ‖star z^n-1‖ = ‖z^n-1‖ := by
          simpa only [star_sub, star_pow, star_one] using norm_star (z^n-1)
        rwa [hleft, hright] at hb
    · simpa only [equivariantRoot, ite_eq_right hi, ite_eq_right hs] using circleRootChoice_spec n hnpos z hz

end PolyCounterexample.Rounding
