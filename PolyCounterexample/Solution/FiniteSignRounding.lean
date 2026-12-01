module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteSignRounding

@[expose] public section
namespace PolyCounterexample.Checked

/-- Finite sign rounding for operators on a complex Hilbert space. -/
theorem finite_sign_rounding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : OperatorRounding.FiniteSignRounding H :=
  OperatorRounding.finite_sign_rounding H

end PolyCounterexample.Checked
