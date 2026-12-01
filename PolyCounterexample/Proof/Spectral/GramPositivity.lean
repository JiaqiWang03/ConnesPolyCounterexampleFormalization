module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem real_combination_norm_sq {ι : Type*} [Fintype ι] (b : ι → ℝ) (v : ι → H) :
    ‖∑ i, (b i : ℂ) • v i‖ ^ 2 =
      ∑ i, ∑ j, (b i * b j) * (inner ℂ (v i) (v j)).re := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i, (b i : ℂ) • v i)
  change (inner ℂ (∑ i, (b i : ℂ) • v i) (∑ i, (b i : ℂ) • v i)).re = _ at h
  rw [← h]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp [mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : (inner ℂ (v j) (v i)).re = (inner ℂ (v i) (v j)).re := by
    simpa only [RCLike.re_to_complex] using (inner_re_symm (𝕜 := ℂ) (v j) (v i))
  rw [hs]

/-- Prove positivity of a finite Gram form by writing it as a sum of squares. -/
theorem gram_squares_nonneg {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (b : ρ → ι → ℝ) (v : ι → H) :
    0 ≤ ∑ i, ∑ j, (∑ r, b r i * b r j) * (inner ℂ (v i) (v j)).re := by
  have h : 0 ≤ ∑ r, ‖∑ i, (b r i : ℂ) • v i‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  simp_rw [real_combination_norm_sq] at h
  have he : (∑ r, ∑ i, ∑ j, (b r i * b r j) * (inner ℂ (v i) (v j)).re) =
      ∑ i, ∑ j, (∑ r, b r i * b r j) * (inner ℂ (v i) (v j)).re := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rwa [he] at h

end PolyCounterexample.Spectral
