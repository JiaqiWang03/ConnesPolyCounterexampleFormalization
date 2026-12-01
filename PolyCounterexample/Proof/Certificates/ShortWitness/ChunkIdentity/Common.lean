module

public import PolyCounterexample.Proof.Certificates.ShortWitness.KernelEvaluation

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity

open PolyCounterexample.Blueprint.ShortWitness

/-- Take `count` entries after dropping `start` entries. -/
def slice {α : Type*} (xs : List α) (start count : ℕ) : List α :=
  (xs.drop start).take count

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity
