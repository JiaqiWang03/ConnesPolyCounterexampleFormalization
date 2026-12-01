module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Arithmetic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

/-- Merge sparse polynomials with explicit recursion fuel, falling back to append at zero fuel. -/
def RawPoly.fuelMerge : ℕ → RawPoly → RawPoly → RawPoly
  | 0, p, q => p ++ q
  | n+1, [], q => q
  | n+1, p, [] => p
  | n+1, (u,c)::p, (v,d)::q =>
    if u = v then
      if c + d = 0 then fuelMerge n p q else (v,c+d)::fuelMerge n p q
    else if u < v then (u,c)::fuelMerge n p ((v,d)::q)
    else (v,d)::fuelMerge n ((u,c)::p) q

theorem RawPoly.fuelMerge_eq (n : ℕ) (p q : RawPoly) (h : p.length + q.length ≤ n) :
    RawPoly.fuelMerge n p q = RawPoly.merge p q := by
  induction n generalizing p q with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hp, hq, fuelMerge, merge]
  | succ n ih =>
    cases p with
    | nil => simp [fuelMerge, merge]
    | cons a p =>
      cases q with
      | nil => simp [fuelMerge, merge]
      | cons b q =>
        obtain ⟨u,c⟩ := a
        obtain ⟨v,d⟩ := b
        simp only [List.length_cons] at h
        rw [fuelMerge, merge]
        have h₁ := ih p q (by omega)
        have h₂ := ih p ((v,d)::q) (by simp only [List.length_cons]; omega)
        have h₃ := ih ((u,c)::p) q (by simp only [List.length_cons]; omega)
        rw [h₁, h₂, h₃]

/-- Merge using exactly enough fuel to agree with the structural merge. -/
def RawPoly.fastMerge (p q : RawPoly) := fuelMerge (p.length + q.length) p q

theorem RawPoly.eval_fastMerge (p q : RawPoly) :
    (fastMerge p q).eval = p.eval + q.eval := by
  rw [fastMerge, fuelMerge_eq _ _ _ le_rfl, eval_merge]

/-- Sum sparse polynomials by a fuel-bounded balanced merge tree. -/
def RawPoly.balancedSum : ℕ → List RawPoly → RawPoly
  | 0, xs => xs.foldr fastMerge []
  | n+1, xs =>
    match xs with
    | [] => []
    | [p] => p
    | a::b::tl =>
      let ps := a::b::tl
      fastMerge (balancedSum n (ps.take (ps.length / 2))) (balancedSum n (ps.drop (ps.length / 2)))

/-- Balanced merging evaluates to the ordinary sum of the input polynomials. -/
theorem RawPoly.eval_balancedSum (n : ℕ) (ps : List RawPoly) :
    (balancedSum n ps).eval = (ps.map RawPoly.eval).sum := by
  induction n generalizing ps with
  | zero =>
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      change (fastMerge a (balancedSum 0 ps)).eval = a.eval + (ps.map RawPoly.eval).sum
      rw [eval_fastMerge, ih]
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons a ps =>
      cases ps with
      | nil => simp [balancedSum]
      | cons b ps =>
        rw [balancedSum, eval_fastMerge, ih, ih, ← List.sum_append, ← List.map_append,
          List.take_append_drop]

end PolyCounterexample.Blueprint.ShortWitness
