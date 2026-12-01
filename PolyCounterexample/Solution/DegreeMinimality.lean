module

public import PolyCounterexample.Proof.Algebra.DegreeMinimality

@[expose] public section
namespace PolyCounterexample.Checked

/-- The degree-three minimality statement in `n` variables. -/
theorem degree_three_minimality (n : ℕ) : DegreeThreeMinimality n :=
  PolyCounterexample.degree_three_minimality n

end PolyCounterexample.Checked
