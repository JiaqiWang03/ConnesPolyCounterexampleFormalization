module

public import PolyCounterexample.Spec.OneVariableMinimality
public import PolyCounterexample.Proof.Algebra.OneVariableReduction

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The one-variable case satisfies the stated minimality conclusion. -/
theorem one_variable_minimality (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    OneVariableMinimality A := by
  intro p hp hs τ a ha hn
  rw [← singleRealPolynomial_evaluate p hp]
  apply real_polynomial_contraction_trace_nonnegative τ (singleRealPolynomial p) _ a ha hn
  intro t ht
  rw [singleRealPolynomial_scalar p hp]
  exact hs t ht

end PolyCounterexample
