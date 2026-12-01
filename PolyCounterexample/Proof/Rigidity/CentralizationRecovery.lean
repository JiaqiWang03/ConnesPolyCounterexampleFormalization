module

public import PolyCounterexample.Proof.Rigidity.OrbitControl
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- A three-orbit is constant when its cyclic generator commutes with the entry. -/
theorem threeOrbit_eq_of_commute (r a : G) (h : Commute r a) (i : Fin 3) :
    threeOrbit r a i = a := by
  fin_cases i
  · rfl
  · change r*a*r⁻¹ = a
    rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]
  · change r⁻¹*a*r = a
    rw [h.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Centralization extends to powers, reflection, and the root three-orbit. -/
theorem centralization_bounds (t q x z : G) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : q*q = 1) (hqt : q*t*q = t⁻¹)
    (htx : L.commDist t x ≤ ε) (hvz : L.commDist (t^3) z ≤ ε) :
    L.commDist (t^3) x ≤ 3*ε ∧ L.commDist (t^3) (q*x*q) ≤ 3*ε ∧
      ∀ i : Fin 3, L.commDist (t^3) (threeOrbit (t^2) z i) ≤ 3*ε := by
  have hx : L.commDist (t^3) x ≤ 3*ε := by
    have he := L.commDist_power_right x t 3
    rw [L.commDist_swap x t, L.commDist_swap x (t^3)] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqx : q*(q*x*q)*q = x := by
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  have hy : L.commDist (t^3) (q*x*q) ≤ 3*ε := by
    have he := L.commDist_conjugate (t^3) (q*x*q) q
    rw [hqi, hqx, conjugation_power hq hqt, L.commDist_inv_left] at he
    exact he.symm.trans_le hx
  have hrv : Commute (t^2) (t^3) := by
    change t^2*t^3 = t^3*t^2
    rw [← pow_add, ← pow_add]
  have hz (i : Fin 3) : L.commDist (t^3) (threeOrbit (t^2) z i) ≤ 3*ε := by
    have he : L.commDist (threeOrbit (t^2) (t^3) i) (threeOrbit (t^2) z i) =
        L.commDist (t^3) z := by
      fin_cases i
      · rfl
      · exact L.commDist_conjugate (t^3) z (t^2)
      · change L.commDist ((t^2)⁻¹*t^3*t^2) ((t^2)⁻¹*z*t^2) = L.commDist (t^3) z
        simpa only [inv_inv] using L.commDist_conjugate (t^3) z (t^2)⁻¹
    rw [threeOrbit_eq_of_commute (t^2) (t^3) hrv i] at he
    exact he.trans_le (hvz.trans (by linarith))
  exact ⟨hx, hy, hz⟩

open ThomGame.Analysis FullRelations

/-- All five centralization defects of the actual full dictionary. -/
theorem centralization_from_intermediate {n : ℕ} (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (hq : q*q = 1) (hqt : q*t*q = t⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε)
    (g : Fin 5) :
    unitaryDist (UnitaryReadout.full x a t z q FullRelations.v * UnitaryReadout.full x a t z q (basic g))
      (UnitaryReadout.full x a t z q (basic g) * UnitaryReadout.full x a t z q FullRelations.v) ≤ 3*ε := by
  let L := matrixInvariantLength n
  have htx : L.commDist t x ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [UnitaryReadout.intermediate, unitaryGroupCommutator, L, matrixInvariantLength] using h 3 (by decide)
  have hvz : L.commDist (t^3) z ≤ ε := by
    rw [L.commDist_eq_value]
    simpa [UnitaryReadout.intermediate, UnitaryReadout.v, unitaryGroupCommutator, L, matrixInvariantLength] using h 16 (by decide)
  obtain ⟨hx, hy, hz⟩ := centralization_bounds L t q x z hε hq hqt htx hvz
  rw [unitaryDist_eq_length]
  change L.commDist (UnitaryReadout.full x a t z q FullRelations.v) (UnitaryReadout.full x a t z q (basic g)) ≤ _
  fin_cases g
  · simpa [UnitaryReadout.full, UnitaryReadout.v, basic, FullRelations.x, FullRelations.v, finiteGenerator, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z] using hx
  · simpa [UnitaryReadout.full, UnitaryReadout.v, UnitaryReadout.y, basic, FullRelations.y, FullRelations.v, finiteGenerator, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z] using hy
  · simpa [UnitaryReadout.full, UnitaryReadout.v, basic, FullRelations.z, FullRelations.v, finiteGenerator, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z, threeOrbit] using hz 0
  · simpa [UnitaryReadout.full, UnitaryReadout.v, UnitaryReadout.z2, UnitaryReadout.r, basic, FullRelations.z, FullRelations.v, finiteGenerator, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z, threeOrbit] using hz 1
  · simpa [UnitaryReadout.full, UnitaryReadout.v, UnitaryReadout.z3, UnitaryReadout.r, basic, FullRelations.z, FullRelations.v, finiteGenerator, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z, threeOrbit] using hz 2

end PolyCounterexample.Rigidity
