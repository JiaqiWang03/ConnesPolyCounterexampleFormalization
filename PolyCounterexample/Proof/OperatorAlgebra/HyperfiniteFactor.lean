module

public import PolyCounterexample.Proof.Algebra.FinitaryPermutations
public import PolyCounterexample.Proof.OperatorAlgebra.LambdaFactor
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.HyperfiniteModel

open GroupModel

/-- There are infinitely many finitary permutations of the natural numbers. -/
instance group_infinite : Infinite Group := by
  have hi : Function.Injective (fun n : ℕ => swap 0 (n+1)) := by
    intro n m h
    have he := congrArg (fun σ : Group => (σ : Equiv.Perm ℕ) 0) h
    simpa using he
  exact Infinite.of_injective _ hi

/-- The concrete group factor of finitary permutations is a separable II₁
factor. The finite-subgroup approximation is supplied separately. -/
theorem concrete_factor : SeparableII1GroupFactor Group := by
  refine ⟨inferInstance,groupVonNeumann_infiniteDimensional,?_,?_,regularTrace_one,
    ?_,?_,?_,groupVonNeumann_WOT_closed,regularTrace_WOT_continuous⟩
  · intro T hT hc
    exact icc_center_scalar group_icc hT hc
  · intro T hT hi
    exact groupVonNeumann_finite hT hi
  · intro T
    rw [regularTrace_square]
    positivity
  · intro T hT ht
    exact groupVonNeumann_trace_faithful hT ht
  · intro S T hS hT
    exact groupVonNeumann_trace_commute hS hT

end PolyCounterexample.HyperfiniteModel
