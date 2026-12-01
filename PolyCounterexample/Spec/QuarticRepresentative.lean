module

public import PolyCounterexample.Spec.QuarticCollection
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
namespace PolyCounterexample.Quartic

namespace Certificate

local instance representativeWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

/-- Twice the representative of a single word. The factor two permits an
integer-linear definition even for individual non-Hermitian monomials. -/
def doubledWordRaw (u : MultiWord 37) : Raw :=
  let w := cyclicKey u
  let v := cyclicKey (star w)
  if w = v then
    match (rotations w).filter (fun u => u = star u) with
    | [] => [(w,1),(star w,1)]
    | a::as => [(leastWord a as,2)]
  else if compare w.toList v.toList = .lt then [(w,2)] else [(star v,2)]

end Certificate

open Certificate

/-- The exact linear collection rule 2H, with reversal pairing, least
palindromic rotation and equal splitting in the non-palindromic case. -/
noncomputable def doubledCollection : Polynomial37 →ₗ[GaussianInt] Polynomial37 :=
  (Finsupp.linearCombination GaussianInt (fun w => denote (doubledWordRaw w))).comp
    (MonoidAlgebra.coeffLinearEquiv GaussianInt).toLinearMap

end PolyCounterexample.Quartic
