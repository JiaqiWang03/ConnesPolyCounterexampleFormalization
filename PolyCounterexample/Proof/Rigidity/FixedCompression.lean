module

public import PolyCounterexample.Proof.Rigidity.FixedRootActions
public import PolyCounterexample.Proof.Rigidity.ActionIndices
public import PolyCounterexample.Proof.Rigidity.ActionCommutatorBounds
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 800000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis Certificate

/-- The 24 compression tests whose basic entry is fixed by the action. -/
theorem fixed_compression_from_intermediate {n : ℕ} (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : t^6 = 1) (hq : q*q = 1) (hqt : q*t*q = t⁻¹) (hqz : q*z*q = z⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε)
    (j : Fin 6) (g : Fin 5) (hfixed : FullRelations.basic g ≠ FullRelations.z (FullRelations.actionPair j).2) :
    unitaryDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j * UnitaryReadout.full x a t z q (FullRelations.basic g))
      (UnitaryReadout.full x a t z q (FullRelations.basic g) * FullRelations.actionTuple (UnitaryReadout.full x a t z q) j) ≤ 18*ε := by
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
  have hax : L.commDist a x ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator] using h 4 (by decide)
  have hcross : L.dist (a*(t^2*a*(t^2)⁻¹)) ((q*a*q)*(t^2*a*(t^2)⁻¹)*a) ≤ ε := by
    simpa [L, matrixInvariantLength, InvariantLength.dist, UnitaryReadout.intermediate,
      UnitaryReadout.aPlus, UnitaryReadout.b, UnitaryReadout.r] using h 12 (by decide)
  have haz : L.commDist a z ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator] using h 13 (by decide)
  have haz3 : L.commDist a (threeOrbit (t^2) z 2) ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.z3, UnitaryReadout.r, threeOrbit] using h 14 (by decide)
  obtain ⟨hAx,hBx,hAy,hBy⟩ := action_commutator_bounds L (t^2) q a x hε hq hord.2.2.1 hrx hax hcross
  obtain ⟨hAz,hBz⟩ := fixed_root_actions L (t^2) q a z hord.1 hq hord.2.2.1 hqz haz haz3
  have hx : L.commDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j) x ≤ 18*ε := by
    rw [full_action_orbit]
    split
    · exact hBx _
    · exact hAx _
  have hy : L.commDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j) (q*x*q) ≤ 18*ε := by
    rw [full_action_orbit]
    split
    · exact hBy _
    · exact hAy _
  have hz (k : Fin 3) (hk : k ≠ (FullRelations.actionPair j).2) :
      L.commDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j) (threeOrbit (t^2) z k) ≤ 18*ε := by
    have hi := action_fixed_index j k hk
    by_cases hb : actionIsReflected j = true
    · have hi' : k-actionOrbitIndex j ≠ 2 := by simpa [hb] using hi
      have he := (hBz (actionOrbitIndex j) k hi').trans (show ε ≤ 18*ε by linarith)
      simpa [full_action_orbit, hb] using he
    · have hi' : k-actionOrbitIndex j ≠ 1 := by simpa [hb] using hi
      have he := (hAz (actionOrbitIndex j) k hi').trans (show ε ≤ 18*ε by linarith)
      simpa [full_action_orbit, hb] using he
  rw [unitaryDist_eq_length]
  change L.commDist (FullRelations.actionTuple (UnitaryReadout.full x a t z q) j)
    (UnitaryReadout.full x a t z q (FullRelations.basic g)) ≤ _
  rw [full_basic_values]
  fin_cases g
  · exact hx
  · exact hy
  · have hk : (0 : Fin 3) ≠ (FullRelations.actionPair j).2 := by
      intro he; apply hfixed; rw [← he]; rfl
    exact hz 0 hk
  · have hk : (1 : Fin 3) ≠ (FullRelations.actionPair j).2 := by
      intro he; apply hfixed; rw [← he]; rfl
    exact hz 1 hk
  · have hk : (2 : Fin 3) ≠ (FullRelations.actionPair j).2 := by
      intro he; apply hfixed; rw [← he]; rfl
    exact hz 2 hk

end PolyCounterexample.Rigidity
