module

public import PolyCounterexample.Spec.MatrixMoments
public import PolyCounterexample.Proof.Matrix.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- A polynomial moment is the additive trace of the evaluated polynomial. -/
theorem polynomialMoment_eval {A : Type*} [Ring A] (τ : A →+ ℂ) (xs : Fin 6 → A)
    (p : NCPolynomial ℤ) : polynomialMoment (fun w => τ (FreeMonoid.lift xs w)) p = τ (eval xs p) := by
  rw [MonoidAlgebra.lift_unique (eval xs) p]
  simp only [Finsupp.sum, map_sum, map_zsmul]
  simp only [eval,MonoidAlgebra.lift_single,one_smul,polynomialMoment,zsmul_eq_mul]

/-- Matrix trace viewed as an additive map to the complex numbers. -/
def matrixTraceAdd (d : ℕ) : Mat d →+ ℂ where
  toFun := normalizedTrace
  map_zero' := by
    change (d:ℂ)⁻¹*Matrix.trace (0 : Matrix (Fin d) (Fin d) ℂ) = 0
    simp
  map_add' := normalizedTrace_add

/-- The moment coefficient bound is nonnegative. -/
theorem momentCoefficientBound_nonneg (p : NCPolynomial ℤ) : 0 ≤ momentCoefficientBound p :=
  Finset.sum_nonneg (fun w _ => abs_nonneg _)

/-- Nearby evaluations give close polynomial moments with the stated coefficient bound. -/
theorem polynomialMoment_close (s t : Word → ℂ) (p : NCPolynomial ℤ) {ε : ℝ}
    (h : ∀ w ∈ p.coeff.support, ‖s w-t w‖ ≤ ε) :
    ‖polynomialMoment s p-polynomialMoment t p‖ ≤ momentCoefficientBound p*ε := by
  rw [polynomialMoment,polynomialMoment,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w ∈ p.coeff.support, ‖(p.coeff w:ℂ)*(s w-t w)‖ := by
      simpa only [mul_sub] using norm_sum_le (s := p.coeff.support)
        (f := fun w => (p.coeff w:ℂ)*s w-(p.coeff w:ℂ)*t w)
    _ ≤ ∑ w ∈ p.coeff.support, |(p.coeff w:ℝ)| * ε := by
      apply Finset.sum_le_sum
      intro w hw
      rw [norm_mul]
      have hn : ‖(p.coeff w:ℂ)‖ = |(p.coeff w:ℝ)| := by
        rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      rw [hn]
      exact mul_le_mul_of_nonneg_left (h w hw) (abs_nonneg _)
    _ = _ := by rw [momentCoefficientBound,Finset.sum_mul]

/-- Every support word of the fixed polynomial has length at most 72. -/
theorem support_word_length {p : NCPolynomial ℤ} {w : Word} (hw : w ∈ p.coeff.support) :
    w.length ≤ totalDegree p := Finset.le_sup (f := List.length) hw

end PolyCounterexample
