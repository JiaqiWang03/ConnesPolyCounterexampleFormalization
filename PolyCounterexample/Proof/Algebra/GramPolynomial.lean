module

public import PolyCounterexample.Proof.Algebra.AffineGram
public import PolyCounterexample.Proof.Algebra.QuadraticExpansion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ}

/-- The affine coordinate polynomial associated with an optional variable index. -/
def affineLetter : Option (Fin n) → MultiPolynomial n ℂ
  | none => 1
  | some i => multiVariable i

/-- The noncommutative polynomial represented by an affine Gram matrix. -/
def gramPolynomial (G : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : MultiPolynomial n ℂ :=
  ∑ i, ∑ j, (G i j:ℂ) • (affineLetter i*affineLetter j)

/-- Evaluation of an affine letter is the corresponding affine coordinate. -/
theorem affineLetter_eval (x : Fin n → ℝ) (i : Option (Fin n)) :
    multiEval (fun j => (x j:ℂ)) (affineLetter i) = (affineCoordinates x i:ℂ) := by
  cases i <;> simp [affineLetter,affineCoordinates]

/-- The Gram polynomial evaluates to the Gram value of the coordinate vector. -/
theorem gramPolynomial_scalar (G : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) (x : Fin n → ℝ) :
    multiEval (fun j => (x j:ℂ)) (gramPolynomial G) = (gramValue G (affineCoordinates x):ℂ) := by
  simp only [gramPolynomial,gramValue,map_sum,map_smul,map_mul,affineLetter_eval,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.ofReal_mul,smul_eq_mul]
  ring

/-- A real affine polynomial equals its explicit affine-coordinate sum. -/
theorem realAffinePolynomial_eq_sum (a : ℝ) (b : Fin n → ℝ) :
    realAffinePolynomial a b = ∑ i : Option (Fin n),
      ((match i with | none => a | some j => b j):ℂ) • affineLetter i := by
  simp only [Fintype.sum_option,affineLetter,realAffinePolynomial]
  congr 1
  change MonoidAlgebra.single 1 (a:ℂ) = (a:ℂ) • MonoidAlgebra.single 1 (1:ℂ)
  rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]

/-- A matrix Gram factorization is exactly a sum of squares of real affine
linear polynomials in the free algebra, before passing to cyclic equivalence. -/
theorem gramPolynomial_factor (B : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    gramPolynomial (B.transpose*B) = ∑ k, (realAffinePolynomial (B k none) (fun i => B k (some i)))^2 := by
  classical
  have hr (k : Option (Fin n)) :
      realAffinePolynomial (B k none) (fun i => B k (some i)) =
        ∑ i, (B k i:ℂ) • affineLetter i := by
    rw [realAffinePolynomial_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> rfl
  simp only [gramPolynomial,Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,
    Finset.sum_smul,Complex.ofReal_mul]
  trans ∑ k, ∑ i, ∑ j, ((B k i:ℂ)*(B k j:ℂ)) • (affineLetter i*affineLetter j)
  · calc
      _ = ∑ i, ∑ k, ∑ j, ((B k i:ℂ)*(B k j:ℂ)) • (affineLetter i*affineLetter j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  · apply Finset.sum_congr rfl
    intro k _
    rw [hr k,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Extracts the affine Gram matrix of a quadratic polynomial. -/
def quadraticGram (p : MultiPolynomial n ℂ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none, none => (p.coeff 1).re
  | none, some j => (p.coeff (FreeMonoid.of j)).re/2
  | some i, none => (p.coeff (FreeMonoid.of i)).re/2
  | some i, some j => (p.coeff (doubleWord i j)).re

/-- The extracted quadratic Gram matrix is symmetric. -/
theorem quadraticGram_symmetric (p : MultiPolynomial n ℂ) (hp : star p = p) :
    (quadraticGram p).IsHermitian := by
  apply Matrix.ext
  intro i j
  change quadraticGram p j i = quadraticGram p i j
  cases i with
  | none => cases j <;> rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      have he := congrArg Complex.re (hermitian_reverse_coeff p hp (doubleWord i j))
      have hr : star (doubleWord i j) = doubleWord j i := rfl
      rw [hr] at he
      simpa only [quadraticGram,doubleWord,Complex.star_def,Complex.conj_re] using he

/-- The half-coefficient monomial identity used for Hermitian real parts. -/
theorem single_half (w : MultiWord n) (c : ℂ) :
    (MonoidAlgebra.single w (c/2) : MultiPolynomial n ℂ) =
      (1/2:ℂ) • MonoidAlgebra.single w c := by
  rw [MonoidAlgebra.smul_single,smul_eq_mul]
  congr 1
  ring

/-- Reconstructing a quadratic polynomial from its Gram matrix recovers the polynomial. -/
theorem gramPolynomial_quadraticGram (p : MultiPolynomial n ℂ) :
    gramPolynomial (quadraticGram p) = quadraticExpansion (realPartPolynomial p) := by
  simp only [gramPolynomial,Fintype.sum_option,quadraticGram,affineLetter,
    quadraticExpansion,realPartPolynomial_coeff,one_mul,mul_one,
    multiVariable,MonoidAlgebra.one_def,MonoidAlgebra.single_mul_single,
    MonoidAlgebra.smul_single,smul_eq_mul,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat,
    Finset.sum_add_distrib,doubleWord]
  simp only [single_half,← Finset.smul_sum]
  module

/-- The extracted Gram matrix represents the original quadratic polynomial. -/
theorem quadraticGram_represents (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 2) :
    gramPolynomial (quadraticGram p) = realPartPolynomial p := by
  rw [gramPolynomial_quadraticGram,quadratic_expansion _ (realPartPolynomial_degree p hp)]

end PolyCounterexample
