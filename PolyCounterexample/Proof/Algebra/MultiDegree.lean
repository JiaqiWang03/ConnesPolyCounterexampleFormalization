module

public import PolyCounterexample.Spec.MultiDegree
public import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {R : Type*} [Ring R]
variable {p q : MultiPolynomial n R} {k l : ℕ}

/-- Multivariable degree bounds are monotone. -/
theorem MultiDegreeLE.mono (h : MultiDegreeLE p k) (hkl : k ≤ l) : MultiDegreeLE p l :=
  fun w hw => (h w hw).trans hkl

/-- The zero polynomial satisfies every degree bound. -/
theorem MultiDegreeLE.zero : MultiDegreeLE (0 : MultiPolynomial n R) k := by
  intro w hw
  simpa using hw

/-- Constant polynomials satisfy the zero-degree bound. -/
theorem MultiDegreeLE.constant (c : R) : MultiDegreeLE (MonoidAlgebra.single 1 c : MultiPolynomial n R) k := by
  intro w hw
  have he : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst w
  exact Nat.zero_le _

/-- The unit polynomial satisfies the zero-degree bound. -/
theorem MultiDegreeLE.one : MultiDegreeLE (1 : MultiPolynomial n R) k :=
  MultiDegreeLE.constant 1

/-- Every variable has degree at most one. -/
theorem MultiDegreeLE.variable (j : Fin n) : MultiDegreeLE (multiVariable (R := R) j) 1 := by
  intro w hw
  have he : w = FreeMonoid.of j := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst w
  exact le_refl _

/-- Addition preserves a common multivariable degree bound. -/
theorem MultiDegreeLE.add (hp : MultiDegreeLE p k) (hq : MultiDegreeLE q k) : MultiDegreeLE (p+q) k := by
  classical
  intro w hw
  have hm := Finsupp.support_add (show w ∈ (p.coeff+q.coeff).support from hw)
  rcases Finset.mem_union.mp hm with h | h
  · exact hp w h
  · exact hq w h

/-- Negation preserves multivariable degree bounds. -/
theorem MultiDegreeLE.neg (hp : MultiDegreeLE p k) : MultiDegreeLE (-p) k := by
  intro w hw
  apply hp w
  simpa only [MonoidAlgebra.coeff_neg,Finsupp.support_neg] using hw

/-- Subtraction preserves a common multivariable degree bound. -/
theorem MultiDegreeLE.sub (hp : MultiDegreeLE p k) (hq : MultiDegreeLE q k) : MultiDegreeLE (p-q) k := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Integer scalar multiplication preserves multivariable degree bounds. -/
theorem MultiDegreeLE.zsmul (hp : MultiDegreeLE p k) (m : ℤ) : MultiDegreeLE (m • p) k := by
  intro w hw
  exact hp w (Finsupp.support_smul (show w ∈ (m • p.coeff).support from hw))

/-- Scalar multiplication preserves multivariable degree bounds. -/
theorem MultiDegreeLE.smul (hp : MultiDegreeLE p k) (c : R) : MultiDegreeLE (c • p) k := by
  intro w hw
  exact hp w (Finsupp.support_smul (show w ∈ (c • p.coeff).support from hw))

/-- Multiplication adds multivariable degree bounds. -/
theorem MultiDegreeLE.mul (hp : MultiDegreeLE p k) (hq : MultiDegreeLE q l) : MultiDegreeLE (p*q) (k+l) := by
  classical
  intro w hw
  have hm := MonoidAlgebra.support_coeff_mul_subset p q hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hm
  simpa only [FreeMonoid.length_mul] using Nat.add_le_add (hp u hu) (hq v hv)

/-- Powers multiply multivariable degree bounds. -/
theorem MultiDegreeLE.pow (hp : MultiDegreeLE p k) (m : ℕ) : MultiDegreeLE (p^m) (k*m) := by
  induction m with
  | zero => simpa using (MultiDegreeLE.one : MultiDegreeLE (1 : MultiPolynomial n R) 0)
  | succ m ih =>
    simpa only [pow_succ,Nat.mul_succ] using ih.mul hp

/-- The degree bound is preserved by sums over lists. -/
theorem MultiDegreeLE.listSum (ps : List (MultiPolynomial n R)) (h : ∀ p ∈ ps, MultiDegreeLE p k) :
    MultiDegreeLE ps.sum k := by
  induction ps with
  | nil => exact MultiDegreeLE.zero
  | cons p ps ih =>
    exact (h p (by simp)).add (ih (fun q hq => h q (by simp [hq])))

/-- The degree bound is preserved by finite sums. -/
theorem MultiDegreeLE.finsetSum {ι : Type*} (s : Finset ι) (ps : ι → MultiPolynomial n R)
    (h : ∀ i ∈ s, MultiDegreeLE (ps i) k) : MultiDegreeLE (∑ i ∈ s, ps i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MultiDegreeLE.zero : MultiDegreeLE (0 : MultiPolynomial n R) k)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end PolyCounterexample
