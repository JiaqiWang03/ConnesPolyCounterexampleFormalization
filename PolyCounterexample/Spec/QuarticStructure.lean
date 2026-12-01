module

public import PolyCounterexample.Spec.QuarticRepresentative

@[expose] public section
namespace PolyCounterexample.Quartic

/-- The algebraic structure assertions of Theorem A.6 and the exact rule (A.7).
Both polynomials have the fixed Gaussian-integer coefficients in 37 letters. -/
def QuarticStructure : Prop :=
  star fFlat = fFlat ∧ star fFour = fFour ∧
  fFlat.coeff.support.card = 914 ∧ fFour.coeff.support.card = 387 ∧
  fFlat.coeff.support.sup (fun w => w.toList.length) = 4 ∧
  fFour.coeff.support.sup (fun w => w.toList.length) = 4 ∧
  CyclicEquivalent fFlat fFour ∧ doubledCollection fFlat = (2 : ℤ) • fFour

end PolyCounterexample.Quartic
