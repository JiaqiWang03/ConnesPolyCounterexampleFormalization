module

public import PolyCounterexample.Spec.DegreeMinimality
public import PolyCounterexample.Proof.Algebra.CubicScaling
public import PolyCounterexample.Proof.Algebra.CubicDetector
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
variable {n : ℕ}

/-- The trace of a Hermitian matrix is real. -/
theorem hermitian_matrix_trace_real {d : ℕ} (A : CMatrix d) (hA : star A = A) :
    (Matrix.trace A).im = 0 := by
  have he := congrArg Matrix.trace hA
  change Matrix.trace A.conjTranspose = Matrix.trace A at he
  rw [Matrix.trace_conjTranspose] at he
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  linarith

/-- Nonnegativity on all scaled selfadjoint 3×3 tuples kills the full complex
trace of the cubic part, not merely its real part. -/
theorem cubic_matrix_trace_zero (p : MultiPolynomial n ℂ) (hsa : star p = p)
    (hd : MultiDegreeLE p 3)
    (hpos : ∀ xs : Fin n → CMatrix 3, (∀ i, star (xs i) = xs i) →
      0 ≤ (normalizedTrace (multiEval (R := ℂ) xs p)).re)
    (xs : Fin n → CMatrix 3) (hs : ∀ i, star (xs i) = xs i) :
    Matrix.trace (multiEval xs (multiHomogeneous 3 p)) = 0 := by
  have hre := cubic_trace_real_zero_of_scaling (Matrix.traceLinearMap (Fin 3) ℂ ℂ) xs p hd
    (fun t => by
      have ht := hpos (fun i => (t:ℂ) • xs i) (fun i => by
        rw [star_smul,hs i]
        simp)
      change 0 ≤ (Matrix.trace (multiEval (fun i => (t:ℂ) • xs i) p)).re
      norm_num [normalizedTrace,Complex.div_re] at ht
      have htrace : 0 ≤ (Matrix.trace (multiEval (fun i => t • xs i) p)).re := by linarith
      simpa using htrace)
  have hp3 : star (multiHomogeneous 3 p) = multiHomogeneous 3 p := by
    rw [← multiHomogeneous_star,hsa]
  have he : star (multiEval xs (multiHomogeneous 3 p)) = multiEval xs (multiHomogeneous 3 p) := by
    rw [← multiEval_star xs hs,hp3]
  apply Complex.ext
  · exact hre
  · exact hermitian_matrix_trace_real _ he

namespace CubicDetector

/-- Two choices of closing-edge phase isolate a cyclic coefficient sum. -/
theorem cyclic_coefficients_zero (p : MultiPolynomial n ℂ) (hp : MultiHomogeneous p 3)
    (ht : ∀ xs : Fin n → CMatrix 3, (∀ i, star (xs i) = xs i) →
      Matrix.trace (multiEval xs p) = 0) (a b c : Fin n) :
    p.coeff (tripleWord a b c)+p.coeff (tripleWord b c a)+p.coeff (tripleWord c a b) = 0 := by
  let C := p.coeff (tripleWord a b c)+p.coeff (tripleWord b c a)+p.coeff (tripleWord c a b)
  let D := p.coeff (tripleWord c b a)+p.coeff (tripleWord a c b)+p.coeff (tripleWord b a c)
  have h1 := ht (triangleTuple a b c 1) (triangleTuple_selfadjoint a b c 1)
  rw [triangle_homogeneous_trace a b c 1 p hp] at h1
  have hi := ht (triangleTuple a b c Complex.I) (triangleTuple_selfadjoint a b c Complex.I)
  rw [triangle_homogeneous_trace a b c Complex.I p hp] at hi
  have hs : C+D = 0 := by simpa only [star_one,one_mul] using h1
  have hd : Complex.I*(C-D) = 0 := by
    change Complex.I*C+star Complex.I*D = 0 at hi
    rw [Complex.star_def,Complex.conj_I] at hi
    linear_combination hi
  have he : C-D = 0 := (mul_eq_zero.mp hd).resolve_left Complex.I_ne_zero
  change C = 0
  linear_combination (1/2:ℂ)*hs+(1/2:ℂ)*he

end CubicDetector

end PolyCounterexample
