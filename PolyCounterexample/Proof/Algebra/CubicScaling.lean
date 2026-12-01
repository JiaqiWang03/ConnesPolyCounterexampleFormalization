module

public import PolyCounterexample.Proof.Algebra.HomogeneousParts
public import PolyCounterexample.Proof.Algebra.LowDegreeScalar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Scaling the variables scales a homogeneous polynomial trace by the corresponding power. -/
theorem homogeneous_scaled_trace (τ : A →ₗ[ℂ] ℂ) (xs : Fin n → A)
    (p : MultiPolynomial n ℂ) (k : ℕ) (t : ℝ) :
    (τ (multiEval (fun i => (t:ℂ) • xs i) (multiHomogeneous k p))).re =
      t^k * (τ (multiEval xs (multiHomogeneous k p))).re := by
  rw [multiEval_scale_homogeneous _ _ _ k (multiHomogeneous_homogeneous k p),map_smul]
  change ((t:ℂ)^k * τ (multiEval xs (multiHomogeneous k p))).re = _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The unrestricted scaling step of Proposition A.9. It holds for every
complex linear functional, and needs no trace-zero criterion as an assumption. -/
theorem cubic_trace_real_zero_of_scaling (τ : A →ₗ[ℂ] ℂ) (xs : Fin n → A)
    (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 3)
    (h : ∀ t : ℝ, 0 ≤ (τ (multiEval (fun i => (t:ℂ) • xs i) p)).re) :
    (τ (multiEval xs (multiHomogeneous 3 p))).re = 0 := by
  apply cubic_nonnegative_leading_zero _
    (τ (multiEval xs (multiHomogeneous 2 p))).re
    (τ (multiEval xs (multiHomogeneous 1 p))).re
    (τ (multiEval xs (multiHomogeneous 0 p))).re
  intro t
  have hh := h t
  rw [degree_three_decompose p hp] at hh
  simp only [map_add,Complex.add_re,homogeneous_scaled_trace,pow_one,pow_zero,one_mul] at hh
  nlinarith only [hh]

end PolyCounterexample
