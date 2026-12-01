module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes01

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger01 :
    residualListBudget residualClasses01 = 1615224111373/72000000000000 ∧
    residualClasses01.all residualClassZero = true ∧
    residualClasses01.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
