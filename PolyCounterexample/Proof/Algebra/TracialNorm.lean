module

public import PolyCounterexample.Proof.Algebra.TracialFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

section Algebraic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable (τ : NormalizedTracialFunctional A)

/-- The real trace of a star-product is invariant under swapping its factors. -/
theorem trace_real_star_mul_swap (x y : A) :
    (τ.trace (star x*y)).re = (τ.trace (star y*x)).re := by
  have h := congrArg Complex.re (τ.hermitian (star x*y))
  simpa only [star_mul,star_star,Complex.star_def,Complex.conj_re] using h.symm

/-- Computes the real trace of a scaled square. -/
theorem trace_real_scaled_square (x y : A) (t : ℝ) :
    (τ.trace (star ((t:ℂ) • x+y)*((t:ℂ) • x+y))).re =
    (τ.trace (star x*x)).re*t^2+2*(τ.trace (star x*y)).re*t+(τ.trace (star y*y)).re := by
  simp only [star_add,star_smul,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,map_add,map_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,trace_real_star_mul_swap τ y x]
  ring

/-- The trace inner product satisfies the Cauchy-Schwarz bound. -/
theorem trace_real_cauchy (x y : A) :
    (τ.trace (star x*y)).re^2 ≤ (τ.trace (star x*x)).re*(τ.trace (star y*y)).re := by
  have hp (t : ℝ) := τ.positive ((t:ℂ) • x+y)
  simp only [trace_real_scaled_square τ] at hp
  have hd := discrim_le_zero (fun t => by simpa only [← pow_two] using hp t)
  simp only [discrim] at hd
  nlinarith

/-- The trace two-norm is invariant under the star operation. -/
theorem traceTwoNorm_star (x : A) : traceTwoNorm τ (star x) = traceTwoNorm τ x := by
  simp only [traceTwoNorm,star_star,τ.tracial x (star x)]

/-- The trace two-norm of zero is zero. -/
theorem traceTwoNorm_zero : traceTwoNorm τ (0:A) = 0 := by simp [traceTwoNorm]

/-- The trace two-norm is invariant under negation. -/
theorem traceTwoNorm_neg (x : A) : traceTwoNorm τ (-x) = traceTwoNorm τ x := by
  simp [traceTwoNorm]

/-- The trace two-norm satisfies the triangle inequality. -/
theorem traceTwoNorm_add (x y : A) :
    traceTwoNorm τ (x+y) ≤ traceTwoNorm τ x+traceTwoNorm τ y := by
  have hxy : (τ.trace (star x*y)).re ≤ traceTwoNorm τ x*traceTwoNorm τ y := by
    have h := trace_real_cauchy τ x y
    rw [← traceTwoNorm_sq τ x,← traceTwoNorm_sq τ y] at h
    rw [← mul_pow] at h
    exact le_of_sq_le_sq h (mul_nonneg (traceTwoNorm_nonnegative τ x) (traceTwoNorm_nonnegative τ y))
  have he : traceTwoNorm τ (x+y)^2 = traceTwoNorm τ x^2+
      2*(τ.trace (star x*y)).re+traceTwoNorm τ y^2 := by
    rw [traceTwoNorm_sq,traceTwoNorm_sq,traceTwoNorm_sq]
    simpa using trace_real_scaled_square τ x y 1
  nlinarith [traceTwoNorm_nonnegative τ (x+y),traceTwoNorm_nonnegative τ x,traceTwoNorm_nonnegative τ y]

/-- The real trace is bounded by the trace two-norm. -/
theorem trace_real_le_twoNorm (x : A) : (τ.trace x).re ≤ traceTwoNorm τ x := by
  have h := trace_real_sq_le τ x
  rw [← traceTwoNorm_sq τ x] at h
  nlinarith [traceTwoNorm_nonnegative τ x]

end Algebraic

section Ordered
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : NormalizedTracialFunctional A)

/-- A nonnegative element has nonnegative real trace. -/
theorem trace_nonneg_of_nonneg (x : A) (hx : 0 ≤ x) : 0 ≤ (τ.trace x).re := by
  have hp := τ.positive (CFC.sqrt x)
  rwa [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,← pow_two,CFC.sq_sqrt x hx] at hp

/-- The real trace is monotone on the positive order. -/
theorem trace_mono {x y : A} (h : x ≤ y) : (τ.trace x).re ≤ (τ.trace y).re := by
  have hp := trace_nonneg_of_nonneg τ (y-x) (sub_nonneg.mpr h)
  simpa only [map_sub,Complex.sub_re,sub_nonneg] using hp

/-- A contraction satisfies the stated star-product order bound. -/
theorem contraction_star_mul {x : A} (hx : ‖x‖ ≤ 1) : star x*x ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x)).mp
  rw [CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg x]

/-- Left multiplication satisfies the trace two-norm bound. -/
theorem traceTwoNorm_mul_left (x y : A) (hx : ‖x‖ ≤ 1) :
    traceTwoNorm τ (x*y) ≤ traceTwoNorm τ y := by
  have ho : star (x*y)*(x*y) ≤ star y*y := by
    have h := star_left_conjugate_le_conjugate (contraction_star_mul hx) y
    simpa only [star_mul,mul_assoc,mul_one,one_mul] using h
  have ht := trace_mono τ ho
  rw [← traceTwoNorm_sq,← traceTwoNorm_sq] at ht
  nlinarith [traceTwoNorm_nonnegative τ (x*y),traceTwoNorm_nonnegative τ y]

/-- Right multiplication satisfies the trace two-norm bound. -/
theorem traceTwoNorm_mul_right (x y : A) (hy : ‖y‖ ≤ 1) :
    traceTwoNorm τ (x*y) ≤ traceTwoNorm τ x := by
  rw [← traceTwoNorm_star τ (x*y),star_mul]
  exact (traceTwoNorm_mul_left τ (star y) (star x) (by simpa using hy)).trans_eq (traceTwoNorm_star τ x)

/-- Multiplication by a contraction does not increase the trace two-norm. -/
theorem traceTwoNorm_contraction (x : A) (hx : ‖x‖ ≤ 1) : traceTwoNorm τ x ≤ 1 := by
  have h := trace_mono τ (contraction_star_mul hx)
  rw [τ.normalized,Complex.one_re,← traceTwoNorm_sq] at h
  nlinarith [traceTwoNorm_nonnegative τ x]

/-- The symmetry element satisfies the required norm bound. -/
theorem symmetry_norm_le {S : A} (hs : star S = S) (hss : S*S = 1) : ‖S‖ ≤ 1 := by
  nontriviality A
  have he : ‖S‖*‖S‖ = 1 := by rw [← CStarRing.norm_star_mul_self,hs,hss,norm_one]
  nlinarith [norm_nonneg S]

/-- The tracial Hölder bound needed in Lemma 5.8 is derived from positivity
and the polar sign identity, rather than assumed as an external theorem. -/
theorem trace_real_polar_bound (a S b : A) (hs : star S = S) (hss : S*S = 1)
    (hpolar : S*a = CFC.abs a) (hb : ‖b‖ ≤ 1) :
    (τ.trace (a*b)).re ≤ (τ.trace (CFC.abs a)).re := by
  let c := CFC.sqrt (CFC.abs a)
  have hc : star c = c := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hcc : c*c = CFC.abs a := CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg a)
  have ha : a = S*(c*c) := by rw [hcc,← hpolar,← mul_assoc,hss,one_mul]
  have he : τ.trace (a*b) = τ.trace (star c*(b*S*c)) := by
    rw [ha,hc]
    calc
      τ.trace (S*(c*c)*b) = τ.trace (S*(c*(c*b))) := by simp only [mul_assoc]
      _ = τ.trace ((c*(c*b))*S) := τ.tracial _ _
      _ = τ.trace (c*((c*b)*S)) := by simp only [mul_assoc]
      _ = τ.trace (((c*b)*S)*c) := τ.tracial _ _
      _ = _ := by simp only [mul_assoc]
  have hnorm : ‖b*S‖ ≤ 1 := (norm_mul_le _ _).trans
    (by nlinarith [symmetry_norm_le hs hss,norm_nonneg b,norm_nonneg S])
  have htwo := traceTwoNorm_mul_left τ (b*S) c hnorm
  have hcs := trace_real_cauchy τ c (b*S*c)
  have hh : (τ.trace (star (b*S*c)*(b*S*c))).re ≤ (τ.trace (star c*c)).re := by
    rw [← traceTwoNorm_sq,← traceTwoNorm_sq]
    nlinarith [traceTwoNorm_nonnegative τ (b*S*c),traceTwoNorm_nonnegative τ c]
  have h0 := τ.positive c
  have hp := mul_le_mul_of_nonneg_left hh h0
  rw [hc,hcc] at hcs hp h0
  rw [he,hc]
  exact le_of_sq_le_sq (by nlinarith only [hcs,hp]) h0

end Ordered

end PolyCounterexample
