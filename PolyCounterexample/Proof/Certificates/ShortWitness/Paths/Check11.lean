module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes11

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualPaths11 :
    residualClasses11.all residualPathsCheck = true ∧
    residualClasses11.all residualReducedCheck = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
