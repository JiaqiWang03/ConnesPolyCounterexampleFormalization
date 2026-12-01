module

public import PolyCounterexample.Proof.Quartic.SelectorTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem traceTwoNorm_double (τ : NormalizedTracialFunctional A) (x : A) :
    traceTwoNorm τ ((2 : ℂ) • x) = 2*traceTwoNorm τ x := by
  have h := traceTwoNorm_sq τ ((2 : ℂ) • x)
  simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,
    smul_eq_mul,Complex.mul_re] at h
  norm_num at h
  have hx := traceTwoNorm_sq τ x
  nlinarith [traceTwoNorm_nonnegative τ ((2 : ℂ) • x),traceTwoNorm_nonnegative τ x]

theorem symmetry_projection (s : A) (hs : star s = s) (hss : s^2 = 1) :
    let P := (1/2 : ℂ) • (1+s)
    star P = P ∧ P*P = P := by
  dsimp only
  constructor
  · rw [star_smul,star_add,star_one,hs]
    norm_num
  · have he : (1+s)*(1+s) = (2 : ℂ) • (1+s) := by
      calc
        _ = 1+s+s+s^2 := by noncomm_ring
        _ = _ := by rw [hss]; module
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,he,smul_smul]
    norm_num

theorem selector_as_projection (g s : A) :
    unitarySelector g s = (2 : ℂ) • (selectorAverage g-5*((1/2 : ℂ) • (1+s))) := by
  have h5 (x : A) : (5 : A)*x = (5 : ℂ) • x := by
    rw [Algebra.smul_def]
    exact congrArg (fun c : A => c*x) (map_ofNat (algebraMap ℂ A) 5).symm
  rw [h5]
  unfold unitarySelector selectorAverage
  module

/-- The quantitative clause of A.2, proved algebraically from explicit square
certificates and positivity of the normalized trace. -/
theorem quartic_selector_estimate : QuarticSelectorEstimate := by
  intro A _ _ _ _ τ g s hl hr hs hss
  let P := (1/2 : ℂ) • (1+s)
  obtain ⟨hP,hPP⟩ := symmetry_projection s hs hss
  have h := selector_trace_estimate τ g P hl hr hP hPP
  rw [selector_as_projection,traceTwoNorm_double]
  dsimp only [P] at h
  nlinarith

end PolyCounterexample.Quartic
