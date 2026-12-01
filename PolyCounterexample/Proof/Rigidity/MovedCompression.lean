module

public import PolyCounterexample.Proof.Rigidity.MovedCompressionBounds
public import PolyCounterexample.Proof.Rigidity.FixedCompression
public import PolyCounterexample.Proof.Rigidity.IntegerRecovery
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 800000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis ThomGame.Word Certificate

/-- The full dictionary action tuple agrees with the six abstract actions. -/
theorem full_action_six {n : ℕ} (x a t z q : UnitaryMatrix n) :
    FullRelations.actionTuple (UnitaryReadout.full x a t z q) = sixActions (t^2) q a := by
  funext j
  fin_cases j <;> simp [FullRelations.actionTuple, FullRelations.actionGenerator, UnitaryReadout.full,
    sixActions, UnitaryReadout.b, UnitaryReadout.aPlus, UnitaryReadout.r]

/-- The full dictionary root entries form the expected three-orbit. -/
theorem full_z_values {n : ℕ} (x a t z q : UnitaryMatrix n) (i : Fin 3) :
    UnitaryReadout.full x a t z q (FullRelations.z i) = threeOrbit (t^2) z i := by
  fin_cases i <;> simp [UnitaryReadout.full, FullRelations.z, FullRelations.finiteGenerator,
    FiniteRelations.z, threeOrbit, UnitaryReadout.z2, UnitaryReadout.z3, UnitaryReadout.r]

/-- Evaluate each moved compression target as an abstract root target. -/
theorem full_target_values {n : ℕ} (x a t z q : UnitaryMatrix n) (j : Fin 6) :
    eval (UnitaryReadout.full x a t z q) (FullRelations.targetWord j) =
      rootTarget x (q*x*q) (threeOrbit (t^2) z)
        (min (FullRelations.actionPair j).1 (FullRelations.actionPair j).2)
        (max (FullRelations.actionPair j).1 (FullRelations.actionPair j).2) := by
  fin_cases j <;> simp [FullRelations.targetWord, FullRelations.actionPair, FullRelations.d,
    FullRelations.e, FullRelations.finiteGenerator, FiniteRelations.d, FiniteRelations.e,
    UnitaryReadout.full, UnitaryReadout.d, UnitaryReadout.y, UnitaryReadout.z2, UnitaryReadout.z3,
    UnitaryReadout.r, unitaryGroupCommutator, rootTarget, threeOrbit, eval, FreeGroup.lift_mk, mul_assoc]

/-- The six moved-entry compressions of the actual full dictionary. -/
theorem moved_compression_from_intermediate {n : ℕ} [NeZero n]
    (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : t^6 = 1) (hq : q*q = 1) (hqt : q*t*q = t⁻¹) (hqz : q*z*q = z⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε)
    (j : Fin 6) :
    unitaryDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j *
      UnitaryReadout.full x a t z q (FullRelations.z (FullRelations.actionPair j).2) *
      (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j)⁻¹)
      (eval (UnitaryReadout.full x a t z q) (FullRelations.targetWord j)) ≤ 331*ε := by
  let L := matrixInvariantLength n
  have hord := readout_finite_orders t q hq hqt ht
  have htx : L.commDist t x ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator] using h 3 (by decide)
  have hrx : L.commDist (t^2) x ≤ 2*ε := by
    have he := L.commDist_power_right x t 2
    rw [L.commDist_swap x t, L.commDist_swap x (t^2)] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith
  have hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, UnitaryReadout.d,
      unitaryGroupCommutator] using h 8 (by decide)
  have haz : L.commDist a z ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator] using h 13 (by decide)
  have haz3 : L.commDist a (threeOrbit (t^2) z 2) ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.z3, UnitaryReadout.r, threeOrbit] using h 14 (by decide)
  have hp : L.dist (a*threeOrbit (t^2) z 1*a⁻¹)
      ((x*z*x⁻¹*z⁻¹)⁻¹*((t^2*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(t^2*q))*(x*z*x⁻¹*z⁻¹)*
        ((t^2*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(t^2*q))⁻¹) ≤ ε := by
    simpa [L, matrixInvariantLength, InvariantLength.dist, UnitaryReadout.intermediate,
      UnitaryReadout.p, UnitaryReadout.eTemporary, UnitaryReadout.ell, UnitaryReadout.d,
      UnitaryReadout.z2, UnitaryReadout.r, unitaryGroupCommutator, threeOrbit] using h 15 (by decide)
  have hUx (k : Fin 6) : L.commDist (sixActions (t^2) q a k) x ≤ 18*ε := by
    have hk : FullRelations.basic 0 ≠ FullRelations.z (FullRelations.actionPair k).2 := by
      fin_cases k <;> decide
    have he := fixed_compression_from_intermediate x a t z q hε ht hq hqt hqz h k 0 hk
    rw [unitaryDist_eq_length, full_action_six] at he
    exact he
  have hUy (k : Fin 6) : L.commDist (sixActions (t^2) q a k) (q*x*q) ≤ 18*ε := by
    have hk : FullRelations.basic 1 ≠ FullRelations.z (FullRelations.actionPair k).2 := by
      fin_cases k <;> decide
    have he := fixed_compression_from_intermediate x a t z q hε ht hq hqt hqz h k 1 hk
    rw [unitaryDist_eq_length, full_action_six] at he
    exact he
  have hnb := integer_nonbraid_from_intermediate x a t z q ht hq hqt h
  have hKu := integer_five_step_transport n (FullRelations.actionTuple (UnitaryReadout.full x a t z q)) ε hε hnb
  dsimp only at hKu
  rw [unitaryDist_eq_length, full_action_six] at hKu
  have he := moved_compression_bounds L (t^2) q a x z hε hord.1 hq hord.2.2.1 hqz
    hrx hdz haz haz3 hp hUx hUy hKu j
  dsimp only at he
  rw [unitaryDist_eq_length, full_action_six, full_z_values, full_target_values]
  exact he

end PolyCounterexample.Rigidity
