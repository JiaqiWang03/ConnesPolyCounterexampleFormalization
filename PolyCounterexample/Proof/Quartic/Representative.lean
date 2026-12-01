module

public import PolyCounterexample.Proof.Quartic.Collection
public import PolyCounterexample.Proof.Certificates.QuarticRepresentative
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

open Certificate

theorem collectedPolynomial_exact_rule (m : ℤ) :
    doubledCollection (flatPolynomial m) = (2 : ℤ) • collectedPolynomial m := by
  have hb : doubledCollection (denote baseData) = (2 : ℤ) • denote collectedBaseData := by
    rw [← doubledRaw_sound,base_doubled_checked,scale_sound]
  have hq : doubledCollection (denote q14Data) = (2 : ℤ) • denote collectedQ14Data := by
    rw [← doubledRaw_sound,q14_doubled_checked,scale_sound]
  rw [flatPolynomial,← base_expansion,← q14_expansion,map_add,map_zsmul,hb,hq,collected_expansion]
  module

/-- This verifies H(F♭)=F₄ itself, in the integral form 2H(F♭)=2F₄. -/
theorem fFour_exact_rule : doubledCollection fFlat = (2 : ℤ) • fFour :=
  collectedPolynomial_exact_rule _

end PolyCounterexample.Quartic
