module

public import PolyCounterexample.Proof.Algebra.HomogeneousParts
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

namespace CubicDetector

variable {n : ℕ}

local instance : DecidableEq (MultiWord n) := Classical.decEq _

/-- The three-letter word associated with an ordered triple of indices. -/
def tripleWord (a b c : Fin n) : MultiWord n := FreeMonoid.of a*FreeMonoid.of b*FreeMonoid.of c

/-- The complex indicator of equality between two letters. -/
def letterIndicator (i j : Fin n) : ℂ := if i = j then 1 else 0

/-- The complex indicator of equality between two words. -/
def wordIndicator (w v : MultiWord n) : ℂ := if w = v then 1 else 0

/-- Equality of triple words is equivalent to equality of their three indices. -/
theorem tripleWord_eq (i j k a b c : Fin n) :
    tripleWord i j k = tripleWord a b c ↔ i = a ∧ j = b ∧ k = c := by
  change [i,j,k] = [a,b,c] ↔ _
  simp

/-- The indicator expansion selects the coefficient of a triple word. -/
theorem indicator_triple (i j k a b c : Fin n) :
    letterIndicator i a*letterIndicator j b*letterIndicator k c =
      wordIndicator (tripleWord i j k) (tripleWord a b c) := by
  by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = c <;>
    simp [letterIndicator,wordIndicator,tripleWord_eq,hi,hj,hk]

/-- A triangle with labelled edges. The closing edge carries an arbitrary
complex phase; the reverse edge carries its conjugate. -/
def triangleTuple (a b c : Fin n) (z : ℂ) (i : Fin n) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0,letterIndicator i a,star z*letterIndicator i c],
    ![letterIndicator i a,0,letterIndicator i b],
    ![z*letterIndicator i c,letterIndicator i b,0]]

/-- The triangular detector tuple consists of selfadjoint matrices. -/
theorem triangleTuple_selfadjoint (a b c : Fin n) (z : ℂ) (i : Fin n) :
    star (triangleTuple a b c z i) = triangleTuple a b c z i := by
  ext r s
  change star (triangleTuple a b c z i s r) = triangleTuple a b c z i r s
  fin_cases r <;> fin_cases s <;>
    simp [triangleTuple,letterIndicator,Matrix.star_apply,star_mul,mul_comm]
  all_goals by_cases hi : i = c <;> simp [hi]

/-- The triangular detector computes the designated triple-word trace. -/
theorem triangle_word_trace (a b c i j k : Fin n) (z : ℂ) :
    Matrix.trace (triangleTuple a b c z i*triangleTuple a b c z j*triangleTuple a b c z k) =
      z*(wordIndicator (tripleWord i j k) (tripleWord a b c)+
        wordIndicator (tripleWord i j k) (tripleWord b c a)+
        wordIndicator (tripleWord i j k) (tripleWord c a b))+
      star z*(wordIndicator (tripleWord i j k) (tripleWord c b a)+
        wordIndicator (tripleWord i j k) (tripleWord a c b)+
        wordIndicator (tripleWord i j k) (tripleWord b a c)) := by
  simp only [← indicator_triple]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,Matrix.mul_apply]
  simp only [triangleTuple,
    Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,mul_zero,zero_add,add_zero]
  norm_num
  ring

/-- A summed indicator selects the coefficient of the designated word. -/
theorem sum_coefficient_indicator (p : MultiPolynomial n ℂ) (v : MultiWord n) :
    (∑ w ∈ p.coeff.support, p.coeff w*wordIndicator w v) = p.coeff v := by
  classical
  simp only [wordIndicator,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hv).symm

/-- These 3×3 matrices recover both orientations of every cubic cyclic class,
including words with repeated letters. -/
theorem triangle_homogeneous_trace (a b c : Fin n) (z : ℂ)
    (p : MultiPolynomial n ℂ) (hp : MultiHomogeneous p 3) :
    Matrix.trace (multiEval (triangleTuple a b c z) p) =
      z*(p.coeff (tripleWord a b c)+p.coeff (tripleWord b c a)+p.coeff (tripleWord c a b))+
      star z*(p.coeff (tripleWord c b a)+p.coeff (tripleWord a c b)+p.coeff (tripleWord b a c)) := by
  classical
  have ht (w : MultiWord n) (hw : w ∈ p.coeff.support) :
      Matrix.trace (FreeMonoid.lift (triangleTuple a b c z) w) =
        z*(wordIndicator w (tripleWord a b c)+wordIndicator w (tripleWord b c a)+
          wordIndicator w (tripleWord c a b))+
        star z*(wordIndicator w (tripleWord c b a)+wordIndicator w (tripleWord a c b)+
          wordIndicator w (tripleWord b a c)) := by
    obtain ⟨i,j,k,rfl⟩ := FreeMonoid.length_eq_three.mp (hp w hw)
    simpa only [map_mul,FreeMonoid.lift_eval_of,tripleWord] using triangle_word_trace a b c i j k z
  simp only [multiEval,MonoidAlgebra.lift_apply,Finsupp.sum,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul]
  trans ∑ w ∈ p.coeff.support,
    (z*(p.coeff w*wordIndicator w (tripleWord a b c)+p.coeff w*wordIndicator w (tripleWord b c a)+
      p.coeff w*wordIndicator w (tripleWord c a b))+
    star z*(p.coeff w*wordIndicator w (tripleWord c b a)+p.coeff w*wordIndicator w (tripleWord a c b)+
      p.coeff w*wordIndicator w (tripleWord b a c)))
  · apply Finset.sum_congr rfl
    intro w hw
    rw [ht w hw]
    ring
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_coefficient_indicator]

end CubicDetector

end PolyCounterexample
