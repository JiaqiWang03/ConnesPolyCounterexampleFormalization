module

public import PolyCounterexample.Proof.Certificates.ShortWitness.FuelMerge

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness.RawPoly

-- The inner recursion advances only the right list. The continuation is the
-- already defined merge for the tail of the left list.
def streamMergeRow (a : RawWord × ℚ) (p : RawPoly) (next : RawPoly → RawPoly) : RawPoly → RawPoly
  | [] => a :: p
  | b :: q =>
    if a.1 = b.1 then
      if a.2 + b.2 = 0 then next q else (b.1, a.2 + b.2) :: next q
    else if a.1 < b.1 then a :: next (b :: q)
    else b :: streamMergeRow a p next q

/-- Merge sparse tables in key order without computing either input's length. -/
def streamMerge : RawPoly → RawPoly → RawPoly
  | [], q => q
  | a :: p, q => streamMergeRow a p (streamMerge p) q

/-- The streaming merge returns exactly the same list, including cancellations. -/
theorem fastMerge_eq_streamMerge (p q : RawPoly) : fastMerge p q = streamMerge p q := by
  rw [fastMerge, fuelMerge_eq _ _ _ le_rfl]
  induction p generalizing q with
  | nil => rw [merge, streamMerge]
  | cons a p ih =>
    obtain ⟨u, c⟩ := a
    change merge ((u, c) :: p) q = streamMergeRow (u, c) p (streamMerge p) q
    induction q with
    | nil => simp [merge, streamMergeRow]
    | cons b q iq =>
      obtain ⟨v, d⟩ := b
      rw [merge, streamMergeRow]
      simp only [ih, iq]

/-- Stream each merge in a balanced sum, retaining the original grouping and fuel. -/
def streamBalancedSum : ℕ → List RawPoly → RawPoly
  | 0, xs => xs.foldr streamMerge []
  | n + 1, xs =>
    match xs with
    | [] => []
    | [p] => p
    | a :: b :: rest =>
      let ps := a :: b :: rest
      streamMerge (streamBalancedSum n (ps.take (ps.length / 2)))
        (streamBalancedSum n (ps.drop (ps.length / 2)))

theorem balancedSum_eq_streamBalancedSum (n : ℕ) (ps : List RawPoly) :
    balancedSum n ps = streamBalancedSum n ps := by
  induction n generalizing ps with
  | zero =>
    change ps.foldr fastMerge [] = ps.foldr streamMerge []
    rw [show fastMerge = streamMerge from funext fun p ↦ funext (fastMerge_eq_streamMerge p)]
  | succ n ih =>
    rcases ps with _ | ⟨p, _ | ⟨q, rest⟩⟩ <;>
      simp only [balancedSum, streamBalancedSum, ih, fastMerge_eq_streamMerge]

end PolyCounterexample.Blueprint.ShortWitness.RawPoly
