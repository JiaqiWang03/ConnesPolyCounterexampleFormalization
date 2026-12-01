module

public import PolyCounterexample.Spec.DegreeMinimality
public import PolyCounterexample.Proof.Algebra.CubicDetector
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

namespace CubicDetector

variable {n : ℕ}

/-- Rotate cubic words by one letter and fix all other word lengths. -/
def rotateWord (w : MultiWord n) : MultiWord n :=
  FreeMonoid.ofList (match w.toList with
    | [a,b,c] => [b,c,a]
    | l => l)

/-- Rotation cycles a three-letter word by moving its first letter to the end. -/
theorem rotateWord_triple (a b c : Fin n) : rotateWord (tripleWord a b c) = tripleWord b c a := rfl

/-- Rotation has the stated value in the remaining word cases. -/
theorem rotateWord_other (w : MultiWord n) (hw : w.length ≠ 3) : rotateWord w = w := by
  obtain ⟨l,rfl⟩ := FreeMonoid.ofList.surjective w
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l =>
        cases l with
        | nil => exact (hw rfl).elim
        | cons d l => rfl

/-- Three rotations return a three-letter word to itself. -/
theorem rotateWord_three (w : MultiWord n) : rotateWord (rotateWord (rotateWord w)) = w := by
  by_cases hw : w.length = 3
  · obtain ⟨a,b,c,rfl⟩ := FreeMonoid.length_eq_three.mp hw
    rfl
  · rw [rotateWord_other w hw,rotateWord_other w hw,rotateWord_other w hw]

/-- Cyclic rotation as an equivalence on words. -/
def rotateEquiv : MultiWord n ≃ MultiWord n where
  toFun := rotateWord
  invFun := fun w => rotateWord (rotateWord w)
  left_inv := rotateWord_three
  right_inv := rotateWord_three

/-- The linear map rotating every word in a polynomial. -/
def rotatePolynomial (p : MultiPolynomial n ℂ) : MultiPolynomial n ℂ :=
  .ofCoeff (Finsupp.equivMapDomain rotateEquiv p.coeff)

/-- Rotation permutes coefficients according to rotation of the underlying word. -/
theorem rotatePolynomial_coeff (p : MultiPolynomial n ℂ) (w : MultiWord n) :
    (rotatePolynomial p).coeff w = p.coeff (rotateWord (rotateWord w)) := rfl

/-- Polynomial rotation preserves zero. -/
theorem rotatePolynomial_zero : rotatePolynomial (0 : MultiPolynomial n ℂ) = 0 := by
  ext w
  rfl

/-- Polynomial rotation preserves addition. -/
theorem rotatePolynomial_add (p q : MultiPolynomial n ℂ) :
    rotatePolynomial (p+q) = rotatePolynomial p+rotatePolynomial q := by
  ext w
  rfl

/-- Polynomial rotation sends a monomial to the rotated monomial. -/
theorem rotatePolynomial_single (w : MultiWord n) (c : ℂ) :
    rotatePolynomial (MonoidAlgebra.single w c) = MonoidAlgebra.single (rotateWord w) c := by
  unfold rotatePolynomial
  rw [MonoidAlgebra.coeff_single,Finsupp.equivMapDomain_single]
  rfl

/-- The difference between a cubic polynomial and its rotation has the expected cyclic form. -/
theorem cubic_rotation_difference (p : MultiPolynomial n ℂ) :
    p-rotatePolynomial p ∈ multiCyclicSpan n := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [rotatePolynomial_zero,sub_self]; exact zero_mem _
  | add p q hp hq =>
    rw [rotatePolynomial_add]
    have he : p+q-(rotatePolynomial p+rotatePolynomial q) =
        (p-rotatePolynomial p)+(q-rotatePolynomial q) := by abel
    rw [he]
    exact add_mem hp hq
  | single w c =>
    rw [rotatePolynomial_single]
    by_cases hw : w.length = 3
    · obtain ⟨a,b,d,rfl⟩ := FreeMonoid.length_eq_three.mp hw
      apply Submodule.subset_span
      refine ⟨MonoidAlgebra.single (FreeMonoid.of a) c,
        MonoidAlgebra.single (FreeMonoid.of b*FreeMonoid.of d) 1, ?_⟩
      rw [MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,mul_one,one_mul]
      rfl
    · rw [rotateWord_other w hw,sub_self]
      exact zero_mem _

/-- Vanishing of all cubic cyclic coefficient sums puts the whole polynomial
in the complex span of additive commutators. -/
theorem cubic_cyclic_of_coefficients (p : MultiPolynomial n ℂ) (hp : MultiHomogeneous p 3)
    (hc : ∀ a b c : Fin n,
      p.coeff (tripleWord a b c)+p.coeff (tripleWord b c a)+p.coeff (tripleWord c a b) = 0) :
    p ∈ multiCyclicSpan n := by
  have hz : p+rotatePolynomial p+rotatePolynomial (rotatePolynomial p) = 0 := by
    ext w
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,MonoidAlgebra.coeff_zero,Finsupp.zero_apply,
      rotatePolynomial_coeff,rotateWord_three]
    by_cases hw : w.length = 3
    · obtain ⟨a,b,c,rfl⟩ := FreeMonoid.length_eq_three.mp hw
      change p.coeff (tripleWord a b c)+p.coeff (tripleWord c a b)+p.coeff (tripleWord b c a) = 0
      linear_combination hc a b c
    · simp only [rotateWord_other w hw]
      have he : p.coeff w = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hm
        exact hw (hp w hm)
      rw [he,zero_add,zero_add]
  have hm := add_mem ((multiCyclicSpan n).smul_mem (2:ℂ) (cubic_rotation_difference p))
    (cubic_rotation_difference (rotatePolynomial p))
  have he : (2:ℂ) • (p-rotatePolynomial p)+(rotatePolynomial p-rotatePolynomial (rotatePolynomial p)) =
      (3:ℂ) • p := by
    calc
      _ = (3:ℂ) • p-(p+rotatePolynomial p+rotatePolynomial (rotatePolynomial p)) := by module
      _ = _ := by rw [hz,sub_zero]
  rw [he] at hm
  have hh := (multiCyclicSpan n).smul_mem (1/3:ℂ) hm
  simpa only [smul_smul,one_div_mul_cancel (by norm_num : (3:ℂ) ≠ 0),one_smul] using hh

end CubicDetector

end PolyCounterexample
