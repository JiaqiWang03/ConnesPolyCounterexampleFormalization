module

public import PolyCounterexample.Proof.Rigidity.OrbitControl
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Cyclic and reflected action triples fix the two prescribed root entries. -/
theorem fixed_root_actions (r q a z : G) {ε : ℝ}
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (h0 : L.commDist a z ≤ ε) (h2 : L.commDist a (threeOrbit r z 2) ≤ ε) :
    (∀ i k : Fin 3, k-i ≠ 1 → L.commDist (threeOrbit r a i) (threeOrbit r z k) ≤ ε) ∧
    (∀ i k : Fin 3, k-i ≠ 2 → L.commDist (threeOrbit r (q*a*q) i) (threeOrbit r z k) ≤ ε) := by
  have hA (i k : Fin 3) (hk : k-i ≠ 1) : L.commDist (threeOrbit r a i) (threeOrbit r z k) ≤ ε := by
    rw [threeOrbit_commDist_relative L hr]
    generalize hj : k-i = j
    have hj' : j ≠ 1 := by simpa only [hj] using hk
    fin_cases j
    · exact h0
    · exact False.elim (hj' rfl)
    · exact h2
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqa : q*(q*a*q)*q = a := by
    calc
      _ = (q*q)*a*(q*q) := by group
      _ = a := by rw [hq, one_mul, mul_one]
  refine ⟨hA, ?_⟩
  intro i k hk
  have hsign : (-k)-(-i) ≠ (1 : Fin 3) := by
    fin_cases i <;> fin_cases k
    all_goals first | decide | exact False.elim (hk (by decide))
  have he := L.commDist_conjugate (threeOrbit r (q*a*q) i) (threeOrbit r z k) q
  rw [hqi, threeOrbit_reflection hq hqr, threeOrbit_reflection hq hqr, hqa, hqz,
    threeOrbit_inverse, L.commDist_inv_right] at he
  exact he.symm.trans_le (hA (-i) (-k) hsign)

end PolyCounterexample.Rigidity
