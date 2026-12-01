module

public import PolyCounterexample.Proof.Certificates.QuarticData

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

local instance supportDataWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The support is independent of the positive integer scale. -/
def flatWords : List (MultiWord 37) := 1 :: (baseData.tail.map Prod.fst ++ q14Data.tail.map Prod.fst)

-- Distinct integer keys certify distinct words; no decoding lemma is needed.
private def wordKey (w : MultiWord 37) : Nat :=
  let digits := w.toList.foldl (fun n i => 38 * n + i.val + 1) 0
  let block := if w ∈ baseData.map Prod.fst then 0 else 38 ^ 4
  block + digits * 38 ^ (4 - w.toList.length)

theorem flatWords_nodup : flatWords.Nodup := by
  have h : (flatWords.map wordKey).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map wordKey ((List.isChain_iff_pairwise.mp h).imp fun hab => ne_of_lt hab)

theorem flatWords_length : flatWords.length = 914 := by decide +kernel

/-- The support words have maximum degree four. -/
theorem flatWords_degree : flatWords.toFinset.sup (fun w => w.toList.length) = 4 := by
  apply le_antisymm
  · have h : flatWords.all (fun w => decide (w.toList.length ≤ 4)) = true := by decide +kernel
    exact Finset.sup_le fun w hw =>
      of_decide_eq_true (List.all_eq_true.mp h w (List.mem_toFinset.mp hw))
  · let w : MultiWord 37 := FreeMonoid.ofList [4,35,4,35]
    have hw : w ∈ flatWords := .tail _ (.head _)
    exact Finset.le_sup (f := fun v : MultiWord 37 => v.toList.length) (List.mem_toFinset.mpr hw)

theorem base_tail_nonzero : ∀ wc ∈ baseData.tail, wc.2 ≠ 0 := by decide +kernel

theorem q14_tail_nonzero : ∀ wc ∈ q14Data.tail, wc.2 ≠ 0 := by decide +kernel

end PolyCounterexample.Quartic.Certificate
