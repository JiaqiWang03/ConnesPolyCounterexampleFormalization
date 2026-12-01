module

public import PolyCounterexample.Proof.Algebra.QuadraticRealPart
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ}

/-- The two-letter word associated with an ordered pair of indices. -/
def doubleWord (i j : Fin n) : MultiWord n := FreeMonoid.of i*FreeMonoid.of j

/-- Equality of double words is equivalent to equality of their index pairs. -/
theorem doubleWord_eq (i j a b : Fin n) : doubleWord i j = doubleWord a b ↔ i = a ∧ j = b := by
  change [i,j] = [a,b] ↔ _
  simp

/-- A double word is never the empty word. -/
theorem doubleWord_ne_one (i j : Fin n) : doubleWord i j ≠ 1 := by
  intro he
  have hh := congrArg FreeMonoid.length he
  norm_num [doubleWord] at hh

/-- Double words on distinct index pairs are distinct. -/
theorem doubleWord_ne_of (i j k : Fin n) : doubleWord i j ≠ FreeMonoid.of k := by
  intro he
  have hh := congrArg FreeMonoid.length he
  norm_num [doubleWord] at hh

/-- The explicit quadratic expansion of a multivariable polynomial. -/
def quadraticExpansion (p : MultiPolynomial n ℂ) : MultiPolynomial n ℂ :=
  MonoidAlgebra.single 1 (p.coeff 1)+
    (∑ i, MonoidAlgebra.single (FreeMonoid.of i) (p.coeff (FreeMonoid.of i)))+
    ∑ i, ∑ j, MonoidAlgebra.single (doubleWord i j) (p.coeff (doubleWord i j))

/-- Every quadratic polynomial equals its explicit quadratic expansion. -/
theorem quadratic_expansion (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 2) :
    quadraticExpansion p = p := by
  classical
  ext w
  simp only [quadraticExpansion,MonoidAlgebra.coeff_add,Finsupp.add_apply,MonoidAlgebra.coeff_sum,
    Finsupp.finset_sum_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases hw : w.length ≤ 2
  · interval_cases hk : w.length
    · have he : w = 1 := FreeMonoid.length_eq_zero.mp hk
      subst w
      simp [doubleWord_ne_one,FreeMonoid.of_ne_one]
    · obtain ⟨i,rfl⟩ := FreeMonoid.length_eq_one.mp hk
      have h1 : (1 : MultiWord n) ≠ FreeMonoid.of i := Ne.symm (FreeMonoid.of_ne_one i)
      simp [h1,FreeMonoid.of_injective.eq_iff,doubleWord_ne_of]
    · obtain ⟨i,j,rfl⟩ := FreeMonoid.length_eq_two.mp hk
      change (if (1:MultiWord n) = doubleWord i j then _ else _)+
        (∑ k, if FreeMonoid.of k = doubleWord i j then _ else _)+
        (∑ k, ∑ l, if doubleWord k l = doubleWord i j then _ else _) = _
      have h1 : (1:MultiWord n) ≠ doubleWord i j := Ne.symm (doubleWord_ne_one i j)
      have ho (k : Fin n) : FreeMonoid.of k ≠ doubleWord i j := Ne.symm (doubleWord_ne_of i j k)
      simp [h1,ho,doubleWord_eq,ite_and]
      rfl
  · have hp0 : p.coeff w = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hm
      exact hw (hp w hm)
    have h1 : (1:MultiWord n) ≠ w := by
      intro he
      subst w
      exact hw (by norm_num)
    have ho (i : Fin n) : FreeMonoid.of i ≠ w := by
      intro he
      subst w
      exact hw (by norm_num)
    have htwo (i j : Fin n) : doubleWord i j ≠ w := by
      intro he
      subst w
      exact hw (by norm_num [doubleWord])
    simp [h1,ho,htwo,hp0]

end PolyCounterexample
