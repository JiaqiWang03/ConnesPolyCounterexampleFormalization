module

public import PolyCounterexample.Proof.Algebra.QuadraticSeparation

@[expose] public section
namespace PolyCounterexample.Checked

/-- The separation estimate for the quadratic construction. -/
theorem quadratic_separation : QuadraticSeparation :=
  PolyCounterexample.quadratic_separation

end PolyCounterexample.Checked
