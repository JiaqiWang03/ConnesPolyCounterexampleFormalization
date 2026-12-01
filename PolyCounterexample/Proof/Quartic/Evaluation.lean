module

public import PolyCounterexample.Spec.QuarticEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem evalGaussian_single (xs : Fin 37 → A) (w : MultiWord 37) (c : GaussianInt) :
    evalGaussian xs (MonoidAlgebra.single w c) = (c : ℂ) • FreeMonoid.lift xs w := by
  simp only [evalGaussian,RingHom.comp_apply,complexify37,MonoidAlgebra.mapRingHom_single]
  exact MonoidAlgebra.lift_single _ _ _

@[simp] theorem evalGaussian_T (xs : Fin 37 → A) (j : Fin 37) : evalGaussian xs (T j) = xs j := by
  simp [T,multiVariable,evalGaussian_single]

theorem evalGaussian_smul (xs : Fin 37 → A) (c : GaussianInt) (p : Polynomial37) :
    evalGaussian xs (c • p) = (c : ℂ) • evalGaussian xs p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add,map_add,hp,hq]
  | single w d => simp only [MonoidAlgebra.smul_single,smul_eq_mul,evalGaussian_single,
      GaussianInt.toComplex_mul,mul_smul]

variable [StarRing A] [StarModule ℂ A]

theorem multiWord_eval_star (xs : Fin 37 → A) (hxs : ∀ j, star (xs j) = xs j) (w : MultiWord 37) :
    FreeMonoid.lift xs (star w) = star (FreeMonoid.lift xs w) := by
  rw [FreeMonoid.lift_apply,FreeMonoid.lift_apply]
  change ((List.reverse w).map xs).prod = star ((List.map xs w).prod)
  induction w using List.rec with
  | nil => simp
  | cons j ws ih =>
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,star_mul,hxs,ih]

/-- Evaluation at selfadjoint coordinates intertwines polynomial and ambient stars. -/
theorem evalGaussian_star (xs : Fin 37 → A) (hxs : ∀ j, star (xs j) = xs j) (p : Polynomial37) :
    evalGaussian xs (star p) = star (evalGaussian xs p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [star_add,map_add,hp,hq]
  | single w c =>
    change evalGaussian xs (multiAdjoint (MonoidAlgebra.single w c)) = _
    rw [multiAdjoint_single,evalGaussian_single,evalGaussian_single,
      multiWord_eval_star xs hxs,star_smul]
    exact congrArg (fun z : ℂ => z • star (FreeMonoid.lift xs w)) (GaussianInt.toComplex_star c)

omit [StarRing A] [StarModule ℂ A] in
/-- Cyclic equivalence gives equal traces under every matrix or operator substitution. -/
theorem evalGaussian_trace_cyclic (xs : Fin 37 → A) (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {p q : Polynomial37} (hpq : CyclicEquivalent p q) :
    τ (evalGaussian xs p) = τ (evalGaussian xs q) := by
  have hz : ∀ c ∈ cyclicSpan, τ (evalGaussian xs c) = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨a,b,rfl⟩ := hc
      simp only [map_sub,map_mul,hτ,sub_self]
    | zero => simp
    | add a b ha hb iha ihb => simp only [map_add,iha,ihb,add_zero]
    | smul r a ha ih => simp only [evalGaussian_smul,map_smul,ih,smul_zero]
  simpa only [map_sub,sub_eq_zero] using hz (p-q) hpq

end PolyCounterexample.Quartic
