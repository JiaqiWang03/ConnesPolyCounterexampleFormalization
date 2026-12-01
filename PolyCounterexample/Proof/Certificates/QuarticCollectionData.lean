module

public import PolyCounterexample.Spec.QuarticCollection
public import PolyCounterexample.Proof.Certificates.QuarticData

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

local instance collectionDataWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem q14_collection_checked : hermitianCollect q14Data = collectedQ14Data := by decide +kernel

theorem base_collection_checked : hermitianCollect baseData = collectedBaseData := by decide +kernel

theorem q14_cyclic_checked : cyclicRaw q14Data = cyclicRaw collectedQ14Data := by decide +kernel

theorem base_cyclic_checked : cyclicRaw baseData = cyclicRaw collectedBaseData := by decide +kernel

theorem collectedQ14_adjoint_checked : adj collectedQ14Data = collectedQ14Data := by decide +kernel

theorem collectedBase_adjoint_checked : adj collectedBaseData = collectedBaseData := by decide +kernel

/-- The words occurring in the collected base and quartic certificate data. -/
def collectedWords : List (MultiWord 37) :=
  1 :: (collectedBaseData.tail.map Prod.fst ++ collectedQ14Data.tail.map Prod.fst)

theorem collectedWords_nodup : collectedWords.Nodup := by decide +kernel

theorem collectedWords_length : collectedWords.length = 387 := by decide +kernel

theorem collectedWords_degree : collectedWords.toFinset.sup (fun w => w.toList.length) = 4 := by decide +kernel

theorem collectedBase_tail_nonzero : ∀ wc ∈ collectedBaseData.tail, wc.2 ≠ 0 := by decide +kernel

theorem collectedQ14_tail_nonzero : ∀ wc ∈ collectedQ14Data.tail, wc.2 ≠ 0 := by decide +kernel

end PolyCounterexample.Quartic.Certificate
