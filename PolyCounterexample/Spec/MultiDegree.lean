module

public import PolyCounterexample.Spec.MultiPolynomial

@[expose] public section
namespace PolyCounterexample

/-- Every monomial in the support has total degree at most `k`. -/
def MultiDegreeLE {n : ℕ} {R : Type*} [Semiring R]
    (p : MultiPolynomial n R) (k : ℕ) : Prop :=
  ∀ w ∈ p.coeff.support, w.length ≤ k

end PolyCounterexample
