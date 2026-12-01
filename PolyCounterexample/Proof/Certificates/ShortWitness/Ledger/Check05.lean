module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes05

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger05 :
    residualListBudget residualClasses05 = 42510659665103/1152000000000000 ∧
    residualClasses05.all residualClassZero = true ∧
    residualClasses05.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
