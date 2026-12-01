module

public import PolyCounterexample.Spec.MultiPolynomial
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Ring.Int
public import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {R M : Type*} [NormedRing R] [Monoid M]

/-- The sum of absolute coefficient values, before imposing any algebraic
relations on the monomials. -/
def coefficientNorm (p : MonoidAlgebra R M) : ℝ := p.coeff.sum (fun _ c => ‖c‖)

/-- The coefficient norm is nonnegative. -/
theorem coefficientNorm_nonneg (p : MonoidAlgebra R M) : 0 ≤ coefficientNorm p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The zero polynomial has coefficient norm zero. -/
@[simp] theorem coefficientNorm_zero : coefficientNorm (0 : MonoidAlgebra R M) = 0 := by
  simp [coefficientNorm]

/-- The coefficient norm of a monomial is the norm of its coefficient. -/
@[simp] theorem coefficientNorm_single (w : M) (c : R) :
    coefficientNorm (MonoidAlgebra.single w c) = ‖c‖ := by
  simp [coefficientNorm]

/-- The coefficient norm is subadditive. -/
theorem coefficientNorm_add (p q : MonoidAlgebra R M) :
    coefficientNorm (p+q) ≤ coefficientNorm p+coefficientNorm q := by
  classical
  unfold coefficientNorm
  rw [MonoidAlgebra.coeff_add,
    Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => norm_add_le _ _)

/-- The coefficient norm of a finite sum is bounded by the sum of the norms. -/
theorem coefficientNorm_sum {ι : Type*} (s : Finset ι) (p : ι → MonoidAlgebra R M) :
    coefficientNorm (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coefficientNorm (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (coefficientNorm_add _ _).trans (add_le_add (le_refl _) ih)

/-- The coefficient norm of a list sum is bounded by the sum of the norms. -/
theorem coefficientNorm_list_sum (ps : List (MonoidAlgebra R M)) :
    coefficientNorm ps.sum ≤ (ps.map coefficientNorm).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.sum_cons,List.map_cons] using
      (coefficientNorm_add p ps.sum).trans (add_le_add (le_refl _) ih)

/-- The coefficient norm is submultiplicative. -/
theorem coefficientNorm_mul (p q : MonoidAlgebra R M) :
    coefficientNorm (p*q) ≤ coefficientNorm p*coefficientNorm q := by
  classical
  rw [MonoidAlgebra.mul_def]
  change coefficientNorm (∑ w ∈ p.coeff.support, ∑ v ∈ q.coeff.support,
    MonoidAlgebra.single (w*v) (p.coeff w*q.coeff v)) ≤ _
  refine (coefficientNorm_sum _ _).trans ?_
  unfold coefficientNorm
  rw [Finsupp.sum,Finsupp.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  refine (coefficientNorm_sum _ _).trans ?_
  simp only [coefficientNorm_single,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => norm_mul_le _ _)

/-- Integer scalar multiplication satisfies the expected coefficient-norm bound. -/
theorem coefficientNorm_zsmul (m : ℤ) (p : MonoidAlgebra R M) :
    coefficientNorm (m • p) ≤ ‖m‖*coefficientNorm p := by
  classical
  unfold coefficientNorm
  rw [MonoidAlgebra.coeff_smul,
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply,Finsupp.sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => norm_zsmul_le _ _)

/-- Scalar multiplication bounds the coefficient norm by the scalar norm times the original norm. -/
theorem coefficientNorm_smul (c : R) (p : MonoidAlgebra R M) :
    coefficientNorm (c • p) ≤ ‖c‖*coefficientNorm p := by
  classical
  unfold coefficientNorm
  rw [MonoidAlgebra.coeff_smul,
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply,Finsupp.sum,Finset.mul_sum,smul_eq_mul]
  exact Finset.sum_le_sum (fun _ _ => norm_mul_le _ _)

/-- Every polynomial variable has coefficient norm one. -/
@[simp] theorem coefficientNorm_variable {n : ℕ} [NormOneClass R] (j : Fin n) :
    coefficientNorm (multiVariable (R := R) j) = 1 := by
  simp [multiVariable]

/-- The coefficient norm is subadditive under subtraction. -/
theorem coefficientNorm_sub (p q : MonoidAlgebra R M) :
    coefficientNorm (p-q) ≤ coefficientNorm p+coefficientNorm q := by
  have h := coefficientNorm_zsmul (-1) q
  simp only [neg_one_zsmul,norm_neg,norm_one,one_mul] at h
  rw [sub_eq_add_neg]
  exact (coefficientNorm_add _ _).trans (add_le_add (le_refl _) h)

/-- The coefficient norm is submultiplicative. -/
theorem coefficientNorm_mul_le (p q : MonoidAlgebra R M) {a b : ℝ}
    (hp : coefficientNorm p ≤ a) (hq : coefficientNorm q ≤ b) :
    coefficientNorm (p*q) ≤ a*b :=
  (coefficientNorm_mul p q).trans
    (mul_le_mul hp hq (coefficientNorm_nonneg q) ((coefficientNorm_nonneg p).trans hp))

/-- The coefficient norm of a power is bounded by the corresponding power of the norm. -/
theorem coefficientNorm_pow_le (p : MonoidAlgebra R M) [NormOneClass R] {a : ℝ}
    (hp : coefficientNorm p ≤ a) (n : ℕ) : coefficientNorm (p^n) ≤ a^n := by
  induction n with
  | zero => simp [MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact coefficientNorm_mul_le _ _ ih hp

end PolyCounterexample
