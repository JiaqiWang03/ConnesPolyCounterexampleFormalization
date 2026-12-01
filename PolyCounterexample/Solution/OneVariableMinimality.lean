module

public import PolyCounterexample.Proof.Algebra.OneVariableMinimality

@[expose] public section
namespace PolyCounterexample.Checked

/-- The one-variable minimality statement for an ordered C*-algebra. -/
theorem one_variable_minimality (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    OneVariableMinimality A :=
  PolyCounterexample.one_variable_minimality A

end PolyCounterexample.Checked
