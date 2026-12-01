module

public import PolyCounterexample.Spec.TracialFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open Polynomial
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positivity on squares suffices for positivity on the C*-algebra's positive cone. -/
theorem tracialFunctional_nonnegative (τ : NormalizedTracialFunctional A) (a : A) (ha : 0 ≤ a) :
    0 ≤ (τ.trace a).re := by
  have hs : star (CFC.sqrt a) = CFC.sqrt a := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq
  have h := τ.positive (CFC.sqrt a)
  rwa [hs,CFC.sqrt_mul_sqrt_self a ha] at h

/-- Scalar nonnegativity on the interval implies operator positivity at every selfadjoint
contraction. -/
theorem real_polynomial_contraction_nonnegative (p : ℝ[X])
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval t) (a : A)
    (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) : 0 ≤ aeval a p := by
  nontriviality A
  rw [← cfc_polynomial p a ha]
  apply (cfc_nonneg_iff p.eval a (by fun_prop) ha).mpr
  intro t ht
  have hb : |t| ≤ 1 := by simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem ht).trans hn
  exact hp t (abs_le.mp hb)

/-- The trace of a nonnegative real polynomial at a selfadjoint contraction is nonnegative. -/
theorem real_polynomial_contraction_trace_nonnegative (τ : NormalizedTracialFunctional A)
    (p : ℝ[X]) (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval t) (a : A)
    (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) : 0 ≤ (τ.trace (aeval a p)).re :=
  tracialFunctional_nonnegative τ _ (real_polynomial_contraction_nonnegative p hp a ha hn)

end PolyCounterexample
