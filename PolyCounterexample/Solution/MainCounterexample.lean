module

public import PolyCounterexample.Proof.OperatorAlgebra.OperatorWitness
public import PolyCounterexample.Solution.Main

@[expose] public section
namespace PolyCounterexample.Checked

/-- The fixed polynomial and operator witness form the main counterexample. -/
theorem main_counterexample : MainCounterexample :=
  ⟨polynomial_hermitian M, polynomial_support_card M M_pos, polynomial_degree M M_pos,
    Checked.matrix_positive, concrete_vonNeumann_witness⟩

end PolyCounterexample.Checked
