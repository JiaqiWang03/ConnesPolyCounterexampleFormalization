module

public import PolyCounterexample.Spec.DegreeMinimality
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ}

/-- Algebra homomorphisms commute with multivariable polynomial evaluation. -/
theorem algHom_multiEval {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (xs : Fin n → A) (p : MultiPolynomial n ℂ) :
    f (multiEval xs p) = multiEval (fun i => f (xs i)) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    rw [multiEval_single,multiEval_single,map_smul]
    exact congrArg (fun b : B => c • b) (FreeMonoid.hom_map_lift f.toMonoidHom xs w)

/-- Scalar evaluation annihilates cyclic differences. -/
theorem scalar_eval_cyclic_zero (x : Fin n → ℂ) {p : MultiPolynomial n ℂ}
    (hp : p ∈ multiCyclicSpan n) : multiEval x p = 0 := by
  have hk : multiCyclicSpan n ≤ LinearMap.ker (multiEval x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    change multiEval x (a*b-b*a) = 0
    rw [map_sub,map_mul,map_mul,mul_comm,sub_self]
  exact hk hp

/-- Scalar evaluations agree on cyclically equivalent polynomials. -/
theorem scalar_eval_cyclic_equivalent (x : Fin n → ℂ) {p q : MultiPolynomial n ℂ}
    (hpq : p-q ∈ multiCyclicSpan n) : multiEval x p = multiEval x q := by
  have hz := scalar_eval_cyclic_zero x hpq
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The one-dimensional instance of unrestricted matrix positivity is exactly
positivity on real scalar tuples. -/
theorem scalar_nonnegative_of_matrix (p : MultiPolynomial n ℂ)
    (h : ∀ xs : Fin n → ThomGame.Analysis.CMatrix 1, (∀ i, star (xs i) = xs i) →
      0 ≤ (ThomGame.Analysis.normalizedTrace (multiEval (R := ℂ) xs p)).re)
    (x : Fin n → ℝ) : 0 ≤ (multiEval (fun i => (x i:ℂ)) p).re := by
  let f : ℂ →ₐ[ℂ] ThomGame.Analysis.CMatrix 1 := Matrix.scalarAlgHom (Fin 1) ℂ
  have hs (i : Fin n) : star (f (x i:ℂ)) = f (x i:ℂ) := by
    change star (Matrix.diagonal (fun _ : Fin 1 => (x i:ℂ))) = _
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    simp [f]
  have hp := h (fun i => f (x i:ℂ)) hs
  rw [← algHom_multiEval] at hp
  simpa [f,ThomGame.Analysis.normalizedTrace,Matrix.scalar_apply,Matrix.trace_diagonal] using hp

end PolyCounterexample
