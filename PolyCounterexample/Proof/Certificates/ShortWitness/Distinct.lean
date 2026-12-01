module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual
import Mathlib.Data.List.Sort

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

def residualWordTable : List RawWord :=
  rawResidualClasses.flatMap fun c ↦ c.terms.map RawResidualTerm.word

/-- Recursively split by key bits and check distinctness within the resulting buckets. -/
def splitCheck {α : Type*} [DecidableEq α] (key : α → ℕ) : ℕ → List α → Bool
  | 0, xs => decide xs.Nodup
  | n + 1, xs =>
    let p := fun x ↦ (key x).testBit n
    splitCheck key n (xs.filter p) && splitCheck key n (xs.filter fun x ↦ !p x)

/-- A successful recursive bit-split check proves that the input list has no duplicates. -/
theorem splitCheck_sound {α : Type*} [DecidableEq α] (key : α → ℕ) (n : ℕ) (xs : List α)
    (h : splitCheck key n xs = true) : xs.Nodup := by
  induction n generalizing xs with
  | zero => simpa [splitCheck] using h
  | succ n ih =>
    simp only [splitCheck, Bool.and_eq_true] at h
    apply (List.filter_append_perm (fun x ↦ (key x).testBit n) xs).nodup_iff.mp
    apply (ih _ h.1).append (ih _ h.2)
    rw [List.disjoint_left]
    intro x hx hn
    simp_all

def residualKey (w : List ℤ) := w.foldl (fun h z ↦ (17 * h + (z+18).toNat) % 4096) 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
/-- All words occurring in the residual packet are distinct. -/
theorem residualWordTable_nodup : residualWordTable.Nodup := by
  apply splitCheck_sound residualKey 8
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem residualMatrixTable_nodup : (rawResidualClasses.map RawResidualClass.matrix).Nodup := by
  apply splitCheck_sound residualKey 8
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
