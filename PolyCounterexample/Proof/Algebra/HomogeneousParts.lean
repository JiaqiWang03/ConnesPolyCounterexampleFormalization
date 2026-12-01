module

public import PolyCounterexample.Proof.Algebra.MultiDegree
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ}

/-- Extracts the homogeneous component of a multivariable polynomial at a given degree. -/
def multiHomogeneous (k : ℕ) (p : MultiPolynomial n ℂ) : MultiPolynomial n ℂ :=
  .ofCoeff (p.coeff.filter (fun w => w.length = k))

/-- States that a multivariable polynomial is homogeneous of the specified degree. -/
def MultiHomogeneous (p : MultiPolynomial n ℂ) (k : ℕ) : Prop :=
  ∀ w ∈ p.coeff.support, w.length = k

/-- The homogeneous component keeps coefficients of exactly the requested degree. -/
theorem multiHomogeneous_coeff (k : ℕ) (p : MultiPolynomial n ℂ) (w : MultiWord n) :
    (multiHomogeneous k p).coeff w = if w.length = k then p.coeff w else 0 := by
  classical
  simp only [multiHomogeneous,MonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]

/-- The extracted homogeneous component is homogeneous. -/
theorem multiHomogeneous_homogeneous (k : ℕ) (p : MultiPolynomial n ℂ) :
    MultiHomogeneous (multiHomogeneous k p) k := by
  intro w hw
  by_contra hn
  have he : (multiHomogeneous k p).coeff w = 0 := by rw [multiHomogeneous_coeff,if_neg hn]
  exact Finsupp.mem_support_iff.mp hw he

/-- Taking homogeneous components commutes with the star operation. -/
theorem multiHomogeneous_star (k : ℕ) (p : MultiPolynomial n ℂ) :
    multiHomogeneous k (star p) = star (multiHomogeneous k p) := by
  classical
  ext w
  change (multiHomogeneous k (star p)).coeff w = star ((multiHomogeneous k p).coeff (star w))
  rw [multiHomogeneous_coeff,multiHomogeneous_coeff]
  have hl : (star w).length = w.length := List.length_reverse
  rw [hl]
  split_ifs
  · rfl
  · exact (star_zero ℂ).symm

/-- A degree-three polynomial splits into homogeneous parts of degrees at most three. -/
theorem degree_three_decompose (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 3) :
    p = multiHomogeneous 3 p+multiHomogeneous 2 p+multiHomogeneous 1 p+multiHomogeneous 0 p := by
  classical
  ext w
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,multiHomogeneous_coeff]
  by_cases hw : w ∈ p.coeff.support
  · have hl := hp w hw
    interval_cases he : w.length <;> simp [he]
  · have he := Finsupp.notMem_support_iff.mp hw
    simp [he]

/-- Scaling a lifted tuple agrees with lifting its scalar action. -/
theorem lift_scaled_tuple {A : Type*} [Ring A] [Algebra ℂ A]
    (t : ℂ) (xs : Fin n → A) (w : MultiWord n) :
    FreeMonoid.lift (fun i => t • xs i) w = t^w.length • FreeMonoid.lift xs w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp only [map_one,FreeMonoid.length_one,pow_zero,one_smul]
  | of_mul i w ih =>
    simp only [map_mul,FreeMonoid.lift_eval_of,FreeMonoid.length_mul,FreeMonoid.length_of,ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]
    simp only [pow_one]

/-- Evaluation of a homogeneous polynomial scales by the degree power. -/
theorem multiEval_scale_homogeneous {A : Type*} [Ring A] [Algebra ℂ A]
    (t : ℂ) (xs : Fin n → A) (p : MultiPolynomial n ℂ) (k : ℕ) (hp : MultiHomogeneous p k) :
    multiEval (fun i => t • xs i) p = t^k • multiEval xs p := by
  classical
  simp only [multiEval,MonoidAlgebra.lift_apply,Finsupp.sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [lift_scaled_tuple,hp w hw]
  exact smul_comm _ _ _

end PolyCounterexample
