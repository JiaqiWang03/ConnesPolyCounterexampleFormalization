module

public import PolyCounterexample.Spec.TracialFunctional
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable (τ : NormalizedTracialFunctional A)

/-- The trace of a natural scalar multiple is the corresponding natural multiple of the trace. -/
theorem trace_nat_mul (n : ℕ) (x : A) : τ.trace ((n : A)*x) = (n : ℂ)*τ.trace x := by
  simpa only [nsmul_eq_mul] using map_nsmul τ.trace n x

/-- The trace two-norm is nonnegative. -/
theorem traceTwoNorm_nonnegative (x : A) : 0 ≤ traceTwoNorm τ x := Real.sqrt_nonneg _

/-- The squared trace two-norm is the real trace of the star-product. -/
theorem traceTwoNorm_sq (x : A) : (traceTwoNorm τ x)^2 = (τ.trace (star x*x)).re :=
  Real.sq_sqrt (τ.positive x)

/-- The real-part Cauchy--Schwarz estimate is derived from positivity; it is
not an additional assumption on the trace. -/
theorem trace_real_sq_le (x : A) : (τ.trace x).re^2 ≤ (τ.trace (star x*x)).re := by
  let r := (τ.trace x).re
  have he : star (x-(r : ℂ) • (1 : A))*(x-(r : ℂ) • (1 : A)) =
      star x*x-(r : ℂ) • star x-(r : ℂ) • x+(r^2 : ℂ) • (1 : A) := by
    simp only [star_sub,star_smul,star_one,Complex.star_def,Complex.conj_ofReal,
      sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,mul_one,one_mul]
    module

  have hp := τ.positive (x-(r : ℂ) • (1 : A))
  rw [he] at hp
  simp only [map_add,map_sub,map_smul,τ.normalized,τ.hermitian,Complex.add_re,
    Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero] at hp
  norm_num at hp
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hp
  dsimp only [r] at hp
  nlinarith

/-- The projection defect has the stated Gram trace identity. -/
theorem trace_projection_gram (P x : A) (hP : star P = P) (hPP : P*P = P) :
    τ.trace (P*(star x*x)) = τ.trace (star (x*P)*(x*P)) := by
  rw [star_mul,hP]
  calc
    τ.trace (P*(star x*x)) = τ.trace ((P*P)*(star x*x)) := by rw [hPP]
    _ = τ.trace (P*(P*(star x*x))) := by rw [mul_assoc]
    _ = τ.trace ((P*(star x*x))*P) := τ.tracial _ _
    _ = τ.trace (P*star x*(x*P)) := by simp only [mul_assoc]

/-- The Gram trace of the projection defect is nonnegative. -/
theorem trace_projection_gram_nonnegative (P x : A) (hP : star P = P) (hPP : P*P = P) :
    0 ≤ (τ.trace (P*(star x*x))).re := by
  rw [trace_projection_gram τ P x hP hPP]
  exact τ.positive _

/-- The trace identity for the square of the projection defect. -/
theorem trace_projection_square (P B : A) (hP : star P = P) (hPP : P*P = P) (hB : star B = B) :
    τ.trace (P*B^2) = τ.trace (star (B*P)*(B*P)) := by
  simpa only [hB,pow_two] using trace_projection_gram τ P B hP hPP

/-- Splits the projection trace identity into its two principal summands. -/
theorem trace_projection_split (P B : A) (hP : P*P = P) :
    τ.trace ((B-5*P)^2) = τ.trace ((1-P)*B^2)+τ.trace (P*(B-5)^2) := by
  have he : (B-5*P)^2 = (1-P)*B^2+P*(B-5)^2+5*(P*B-B*P) := by
    noncomm_ring [hP] <;> norm_num <;> abel
  have hz : τ.trace (P*B-B*P) = 0 := by rw [map_sub,τ.tracial P B,sub_self]
  have hn : τ.trace (5*(P*B-B*P)) = (5 : ℂ)*τ.trace (P*B-B*P) := by
    simpa using trace_nat_mul τ 5 (P*B-B*P)
  rw [he,map_add,map_add,hn,hz,mul_zero,add_zero]

end PolyCounterexample
