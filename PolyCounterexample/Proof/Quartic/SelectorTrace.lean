module

public import PolyCounterexample.Spec.QuarticSelectorEstimate
public import PolyCounterexample.Proof.Algebra.TracialFunctional
public import PolyCounterexample.Proof.Quartic.SelectorCertificate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable (τ : NormalizedTracialFunctional A)

theorem trace_four_mul (x : A) : τ.trace (4*x) = (4 : ℂ)*τ.trace x := by
  simpa using trace_nat_mul τ 4 x

theorem trace_five_mul (x : A) : τ.trace (5*x) = (5 : ℂ)*τ.trace x := by
  simpa using trace_nat_mul τ 5 x

theorem trace_two_mul (x : A) : τ.trace (2*x) = (2 : ℂ)*τ.trace x := by
  simpa using trace_nat_mul τ 2 x

theorem selector_trace_comparison (g P : A) (hl : star g*g = 1) (hr : g*star g = 1)
    (hP : star P = P) (hPP : P*P = P) :
    (τ.trace (star (g^5-1)*(g^5-1))).re ≤
      4*(τ.trace ((1-P)*(selectorAverage g)^2)).re+
      5*(τ.trace (P*(5-selectorAverage g))).re := by
  let B := selectorAverage g
  let K := star (g^5-1)*(g^5-1)
  let Q := 1-P
  have hQ : star Q = Q := by simp only [Q,star_sub,star_one,hP]
  have hQQ : Q*Q = Q := by dsimp only [Q]; noncomm_ring [hPP]
  have h0 : 0 ≤ (τ.trace (Q*(4*B^2-K))).re := by
    rw [selector_first_square g hl hr]
    exact trace_projection_gram_nonnegative τ Q _ hQ hQQ
  have h1 : 0 ≤ (τ.trace (P*(5*(5-B)-K))).re := by
    rw [selector_second_squares g hl hr,mul_add,mul_add]
    have he (x : A) : P*(2*(star x*x)) = 2*(P*(star x*x)) := by noncomm_ring
    rw [he,map_add,map_add,trace_two_mul]
    simp only [Complex.add_re,Complex.mul_re]
    rw [show (2 : ℂ).re = (2 : ℝ) by norm_num,show (2 : ℂ).im = 0 by norm_num]
    simp only [zero_mul,sub_zero]
    exact add_nonneg (add_nonneg (trace_projection_gram_nonnegative τ P
      ((g+1)*selectorDistance g*(3-selectorDistance g)) hP hPP)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (trace_projection_gram_nonnegative τ P ((g+1)*selectorDistance g) hP hPP)))
      (trace_projection_gram_nonnegative τ P (selectorDistance g) hP hPP)
  have he0 : Q*(4*B^2-K) = 4*(Q*B^2)-Q*K := by noncomm_ring
  have he1 : P*(5*(5-B)-K) = 5*(P*(5-B))-P*K := by noncomm_ring
  rw [he0,map_sub,trace_four_mul,Complex.sub_re,Complex.mul_re] at h0
  rw [he1,map_sub,trace_five_mul,Complex.sub_re,Complex.mul_re] at h1
  norm_num at h0 h1
  have he : Q*K+P*K = K := by dsimp only [Q]; noncomm_ring
  have ht := congrArg (fun x => (τ.trace x).re) he
  rw [map_add,Complex.add_re] at ht
  change (τ.trace K).re ≤ 4*(τ.trace (Q*B^2)).re+5*(τ.trace (P*(5-B))).re
  linarith

/-- Convert the algebraic square certificates into the tracial fifth-power estimate. -/
theorem selector_trace_estimate (g P : A) (hl : star g*g = 1) (hr : g*star g = 1)
    (hP : star P = P) (hPP : P*P = P) :
    traceTwoNorm τ (g^5-1)^2 ≤ 4*traceTwoNorm τ (selectorAverage g-5*P)^2+
      5*traceTwoNorm τ (selectorAverage g-5*P) := by
  let B := selectorAverage g
  let D := B-5*P
  have hB : star B = B := selectorAverage_star g
  have hD : star D = D := by
    dsimp only [D]
    rw [star_sub,star_mul,star_ofNat,hP,hB]
    noncomm_ring
  have h5B : star (5-B) = 5-B := by rw [star_sub,star_ofNat,hB]
  have hQ : star (1-P) = 1-P := by rw [star_sub,star_one,hP]
  have hQQ : (1-P)*(1-P) = 1-P := by noncomm_ring [hPP]
  have h0 : 0 ≤ (τ.trace ((1-P)*B^2)).re := by
    rw [trace_projection_square τ (1-P) B hQ hQQ hB]
    exact τ.positive _
  have henergy : traceTwoNorm τ D^2 =
      (τ.trace ((1-P)*B^2)).re+(τ.trace (P*(B-5)^2)).re := by
    rw [traceTwoNorm_sq,hD,← pow_two]
    change (τ.trace ((B-5*P)^2)).re = _
    rw [trace_projection_split τ P B hPP,Complex.add_re]
  have hcs := trace_real_sq_le τ ((5-B)*P)
  rw [← trace_projection_square τ P (5-B) hP hPP h5B,τ.tracial (5-B) P,
    show (5-B)^2 = (B-5)^2 by noncomm_ring] at hcs
  have hc : (τ.trace (P*(5-B))).re ≤ traceTwoNorm τ D := by
    nlinarith [traceTwoNorm_nonnegative τ D]
  have h1 : 0 ≤ (τ.trace (P*(B-5)^2)).re := by
    rw [trace_projection_square τ P (B-5) hP hPP (by rw [star_sub,hB,star_ofNat])]
    exact τ.positive _
  have hb := selector_trace_comparison τ g P hl hr hP hPP
  rw [traceTwoNorm_sq]
  change (τ.trace (star (g^5-1)*(g^5-1))).re ≤ 4*traceTwoNorm τ D^2+5*traceTwoNorm τ D
  change (τ.trace (star (g^5-1)*(g^5-1))).re ≤
    4*(τ.trace ((1-P)*B^2)).re+5*(τ.trace (P*(5-B))).re at hb
  linarith

end PolyCounterexample.Quartic
