module

public import PolyCounterexample.Proof.Spectral.ApproximateCommutants

@[expose] public section
namespace PolyCounterexample.Checked

/-- The approximate-commutant bounds used in the spectral argument. -/
theorem approximate_commutants : ApproximateCommutants :=
  Spectral.approximate_commutants

end PolyCounterexample.Checked
