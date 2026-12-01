module

public import PolyCounterexample.Proof.Rigidity.AlgebraBudgets

@[expose] public section
namespace PolyCounterexample.Checked

/-- The spectral tolerance budget used by the rigidity estimates. -/
theorem spectral_tolerance_budget : RigidityParameters.SpectralToleranceBudget :=
  RigidityParameters.spectral_tolerance_budget

/-- The algebra-error budget used by the rigidity estimates. -/
theorem algebra_error_budget : RigidityParameters.AlgebraErrorBudget :=
  RigidityParameters.algebra_error_budget

end PolyCounterexample.Checked
