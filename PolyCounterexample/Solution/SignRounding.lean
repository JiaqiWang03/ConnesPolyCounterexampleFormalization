module

public import PolyCounterexample.Proof.Rigidity.SignRounding

@[expose] public section
namespace PolyCounterexample.Checked

/-- Sign rounding for finite matrix families. -/
theorem matrix_sign_rounding : Rounding.MatrixSignRounding :=
  Rounding.matrix_sign_rounding

end PolyCounterexample.Checked
