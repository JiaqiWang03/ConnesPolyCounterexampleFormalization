module

public import PolyCounterexample.Spec.DegreeMinimality
public import PolyCounterexample.Proof.Algebra.HomogeneousParts
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ}

/-- Reverses every word in a complex multivariable polynomial. -/
def reversePolynomial : MultiPolynomial n ℂ →ₗ[ℂ] MultiPolynomial n ℂ where
  toFun p := .ofCoeff (Finsupp.equivMapDomain ⟨star,star,star_star,star_star⟩ p.coeff)
  map_add' _ _ := by ext w; rfl
  map_smul' _ _ := by ext w; rfl

/-- Reversal replaces each coefficient by the coefficient at the reversed word. -/
theorem reversePolynomial_coeff (p : MultiPolynomial n ℂ) (w : MultiWord n) :
    (reversePolynomial p).coeff w = p.coeff (star w) := rfl

/-- Reversal sends a monomial to the monomial at the reversed word. -/
theorem reversePolynomial_single (w : MultiWord n) (c : ℂ) :
    reversePolynomial (MonoidAlgebra.single w c) = MonoidAlgebra.single (star w) c := by
  change MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain _ (Finsupp.single w c)) = _
  rw [Finsupp.equivMapDomain_single]
  rfl

/-- Extracts the Hermitian real-part polynomial. -/
def realPartPolynomial (p : MultiPolynomial n ℂ) : MultiPolynomial n ℂ :=
  .ofCoeff (p.coeff.mapRange (fun c : ℂ => (c.re:ℂ)) (by rfl))

/-- The real-part polynomial has the averaged conjugate coefficients. -/
theorem realPartPolynomial_coeff (p : MultiPolynomial n ℂ) (w : MultiWord n) :
    (realPartPolynomial p).coeff w = ((p.coeff w).re:ℂ) := rfl

/-- Coefficients of a Hermitian polynomial satisfy the reversal-conjugation identity. -/
theorem hermitian_reverse_coeff (p : MultiPolynomial n ℂ) (hp : star p = p) (w : MultiWord n) :
    p.coeff (star w) = star (p.coeff w) := by
  have he := congrArg (fun q : MultiPolynomial n ℂ => q.coeff (star w)) hp
  change star (p.coeff (star (star w))) = p.coeff (star w) at he
  simpa only [star_star] using he.symm

/-- The real-part polynomial is the average of the polynomial and its adjoint. -/
theorem realPartPolynomial_eq_average (p : MultiPolynomial n ℂ) (hp : star p = p) :
    realPartPolynomial p = (1/2:ℂ) • (p+reversePolynomial p) := by
  ext w
  simp only [realPartPolynomial_coeff,MonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul,
    MonoidAlgebra.coeff_add,Finsupp.add_apply,reversePolynomial_coeff,hermitian_reverse_coeff p hp]
  apply Complex.ext <;> simp [Complex.star_def] <;> ring

/-- Reversal of a word of degree at most two is a cyclic move. -/
theorem quadratic_reverse_difference (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 2) :
    p-reversePolynomial p ∈ multiCyclicSpan n := by
  classical
  have he : p-reversePolynomial p = ∑ w ∈ p.coeff.support,
      (MonoidAlgebra.single w (p.coeff w)-MonoidAlgebra.single (star w) (p.coeff w)) := by
    have hs : (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w)) = p :=
      MonoidAlgebra.sum_coeff_single p
    calc
      _ = (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))-
          reversePolynomial (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w)) := by rw [hs]
      _ = _ := by rw [map_sum,← Finset.sum_sub_distrib]; simp only [reversePolynomial_single]
  rw [he]
  apply sum_mem
  intro w hw
  have hl := hp w hw
  interval_cases hk : w.length
  · have he : w = 1 := FreeMonoid.length_eq_zero.mp hk
    rw [he,star_one,sub_self]
    exact zero_mem _
  · obtain ⟨i,rfl⟩ := FreeMonoid.length_eq_one.mp hk
    have he : star (FreeMonoid.of i : MultiWord n) = FreeMonoid.of i := rfl
    rw [he,sub_self]
    exact zero_mem _
  · obtain ⟨i,j,rfl⟩ := FreeMonoid.length_eq_two.mp hk
    apply Submodule.subset_span
    refine ⟨MonoidAlgebra.single (FreeMonoid.of i) (p.coeff (FreeMonoid.of i*FreeMonoid.of j)),
      MonoidAlgebra.single (FreeMonoid.of j) 1, ?_⟩
    rw [MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,mul_one,one_mul]
    rfl

/-- The quadratic real-part difference has the expected commutator expression. -/
theorem quadratic_realPart_difference (p : MultiPolynomial n ℂ) (hsa : star p = p)
    (hd : MultiDegreeLE p 2) : p-realPartPolynomial p ∈ multiCyclicSpan n := by
  have he : p-realPartPolynomial p = (1/2:ℂ) • (p-reversePolynomial p) := by
    rw [realPartPolynomial_eq_average p hsa]
    module

  rw [he]
  exact (multiCyclicSpan n).smul_mem _ (quadratic_reverse_difference p hd)

/-- Taking the real part preserves the quadratic degree bound. -/
theorem realPartPolynomial_degree (p : MultiPolynomial n ℂ) (hd : MultiDegreeLE p 2) :
    MultiDegreeLE (realPartPolynomial p) 2 := by
  intro w hw
  apply hd w
  apply Finsupp.mem_support_iff.mpr
  intro he
  have hz : (realPartPolynomial p).coeff w = 0 := by rw [realPartPolynomial_coeff,he]; rfl
  exact Finsupp.mem_support_iff.mp hw hz

end PolyCounterexample
