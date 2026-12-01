module

public import PolyCounterexample.Spec.RelationRecovery
public import PolyCounterexample.Proof.Rigidity.SymmetryRecovery
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 800000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis Certificate

/-- Lemma 5.7, recovering the missing three intermediate tests. -/
theorem retained_to_intermediate : RetainedToIntermediateRecovery := by
  intro n _ s a t z q ε hs hq _ hqz _ horder hε h i
  let x := s*z*s
  let L := matrixInvariantLength n
  obtain ⟨hp, hd, hc⟩ := symmetry_recovery_bounds L hs hq horder hqz
  have hret (k : Fin 15) : unitaryLength (UnitaryReadout.retained s a t z q k) ≤ 3*ε :=
    (h k).trans (by linarith)
  have hx5 : unitaryLength (x^5) ≤ 3*ε := by
    change unitaryLength (x^5) = unitaryLength (z^5) at hp
    rw [hp]
    simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 7
  have hdz : unitaryLength (unitaryGroupCommutator (UnitaryReadout.d x z) z) ≤ 3*ε := by
    simp only [InvariantLength.commDist_eq_value] at hd
    change unitaryLength (unitaryGroupCommutator (UnitaryReadout.d x z) z) =
      unitaryLength (unitaryGroupCommutator (UnitaryReadout.d x z) x) at hd
    rw [hd]
    simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 5
  have hcx : unitaryLength (unitaryGroupCommutator (UnitaryReadout.c x q) x) ≤ 3*ε := by
    simp only [InvariantLength.commDist_eq_value] at hc
    change unitaryLength (unitaryGroupCommutator (UnitaryReadout.c x q) x) ≤
      3 * unitaryLength (unitaryGroupCommutator (UnitaryReadout.d x z) x) at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (h 5) (by norm_num))
  fin_cases i
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 0
  · simpa [UnitaryReadout.intermediate, x] using hx5
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 7
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 2
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 3
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 4
  · simpa [UnitaryReadout.intermediate, x] using hcx
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 5
  · simpa [UnitaryReadout.intermediate, x] using hdz
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 6
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 8
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 9
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 10
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 11
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 12
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 13
  · simpa [UnitaryReadout.intermediate, UnitaryReadout.retained, x] using hret 14

end PolyCounterexample.Rigidity
