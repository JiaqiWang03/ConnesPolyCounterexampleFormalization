module

public import PolyCounterexample.Proof.Rigidity.FiniteTransport

@[expose] public section
namespace PolyCounterexample.Checked

/-- Transport of commutator bounds through the finite rigidity construction. -/
theorem commutator_transport : CommutatorTransportEstimate :=
  Rigidity.commutator_transport_estimate

/-- Recovery of the integer braid relations. -/
theorem integer_braid_recovery : IntegerBraidRecovery :=
  Rigidity.integer_braid_recovery

/-- The five-step transport estimate for integer relations. -/
theorem integer_five_step_transport : IntegerFiveStepTransport :=
  Rigidity.integer_five_step_transport

end PolyCounterexample.Checked
