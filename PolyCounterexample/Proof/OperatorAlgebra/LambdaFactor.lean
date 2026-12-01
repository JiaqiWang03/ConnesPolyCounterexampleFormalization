module

public import PolyCounterexample.Spec.II1Factor
public import PolyCounterexample.Proof.Algebra.FreeProductICC
public import PolyCounterexample.Proof.Algebra.GroupCountability
public import PolyCounterexample.Proof.OperatorAlgebra.GroupDimension
public import PolyCounterexample.Proof.OperatorAlgebra.WeakClosure
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The canonical inclusion of `Lambda` into the specified free-product factor is injective. -/
theorem lambdaToFactor_injective : Function.Injective lambdaToFactor :=
  Monoid.Coprod.inl_injective

/-- The specified free-product factor group is countable. -/
instance factorGroup_countable : Countable FactorGroup := by infer_instance

/-- The specified free-product factor group is infinite. -/
instance factorGroup_infinite : Infinite FactorGroup :=
  Infinite.of_injective (Monoid.Coprod.inr : FreeGroup Bool →* FactorGroup)
    Monoid.Coprod.inr_injective

/-- The specified free-product factor group has infinite nonidentity conjugacy classes. -/
theorem factorGroup_icc : HasInfiniteConjugacyClasses FactorGroup := coprod_freeTwo_icc Lambda

/-- All analytic and algebraic properties in the concrete II₁ characterization
are proved for the literal free product Λ * F₂. -/
theorem specified_factor : SpecifiedFactor := by
  refine ⟨inferInstance,inferInstance,groupVonNeumann_infiniteDimensional,?_,?_,
    regularTrace_one,?_,?_,?_,groupVonNeumann_WOT_closed,regularTrace_WOT_continuous⟩
  · intro T hT hc
    exact icc_center_scalar factorGroup_icc hT hc
  · intro T hT hi
    exact groupVonNeumann_finite hT hi
  · intro T
    rw [regularTrace_square]
    positivity
  · intro T hT ht
    exact groupVonNeumann_trace_faithful hT ht
  · intro S T hS hT
    exact groupVonNeumann_trace_commute hS hT

end PolyCounterexample.GroupModel
