module

public import PolyCounterexample.Proof.Rigidity.FiniteRootSystem
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 800000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis Certificate

/-- All 47 root-family defects in Lemma 5.6. The bound 140ε suffices for
the original final 2^13ε tolerance; no change to that final constant is made. -/
theorem finite_roots_from_intermediate {n : ℕ} (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : t^6 = 1) (hq : q*q = 1) (hqt : q*t*q = t⁻¹) (hqz : q*z*q = z⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε) :
    FiniteRelations.Defects (FullRelations.finiteTuple (UnitaryReadout.full x a t z q)) (140*ε) := by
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
  have hzz : L.commDist z (threeOrbit (t^2) z 1) ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.z2, UnitaryReadout.r, threeOrbit] using h 5 (by decide)
  have hcx : L.commDist (x*(q*x*q)*x⁻¹*(q*x*q)⁻¹) x ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.c, UnitaryReadout.y] using h 6 (by decide)
  have hdx : L.commDist (x*z*x⁻¹*z⁻¹) x ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.d] using h 7 (by decide)
  have hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.d] using h 8 (by decide)
  have hdz1 : L.commDist (x*z*x⁻¹*z⁻¹) (threeOrbit (t^2) z 1) ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate, unitaryGroupCommutator,
      UnitaryReadout.d, UnitaryReadout.z2, UnitaryReadout.r, threeOrbit] using h 9 (by decide)
  have hxp : L.value (x^5) ≤ ε := by
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate] using h 1 (by decide)
  have hzp : L.value (z^5) ≤ ε := by
    simpa [L, matrixInvariantLength, UnitaryReadout.intermediate] using h 2 (by decide)
  have hf := finite_root_system L (t^2) q x z hε hord.1 hq hord.2.2.1 hqz
    hrx hzz hcx hdx hdz hdz1 hxp hzp
  have hread : FullRelations.finiteTuple (UnitaryReadout.full x a t z q) =
      rootTuple x (q*x*q) (threeOrbit (t^2) z) := by
    funext g
    fin_cases g <;> simp [FullRelations.finiteTuple, FullRelations.finiteGenerator, UnitaryReadout.full,
      rootTuple, UnitaryReadout.y, UnitaryReadout.c, UnitaryReadout.d, UnitaryReadout.z2,
      UnitaryReadout.z3, UnitaryReadout.r, unitaryGroupCommutator, threeOrbit]
  intro R hR
  rw [unitaryDist_eq_length]
  change L.dist (ThomGame.Word.eval (FullRelations.finiteTuple (UnitaryReadout.full x a t z q)) R.left)
    (ThomGame.Word.eval (FullRelations.finiteTuple (UnitaryReadout.full x a t z q)) R.right) ≤ _
  rw [hread]
  exact hf R hR

end PolyCounterexample.Rigidity
