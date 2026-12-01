module

public import PolyCounterexample.Proof.Matrix.Reconstruction

@[expose] public section
namespace PolyCounterexample.Checked

/-- The matrix reconstruction estimate for approximately commuting tuples. -/
theorem matrix_reconstruction : MatrixReconstruction :=
  PolyCounterexample.matrix_reconstruction

end PolyCounterexample.Checked
