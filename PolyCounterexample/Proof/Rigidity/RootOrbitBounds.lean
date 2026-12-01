module

public import PolyCounterexample.Proof.Rigidity.OrbitControl
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- The d-root commutations needed in Lemma 5.6. The uniform bound 21ε
is slightly looser than the paper's internal 13ε and remains within 2^13ε. -/
theorem root_orbit_bounds (r x z : G) {ε : ℝ} (hε : 0 ≤ ε) (hr : r^3 = 1)
    (hrx : L.commDist r x ≤ 2*ε)
    (hzz : L.commDist z (threeOrbit r z 1) ≤ ε)
    (hdx : L.commDist (x*z*x⁻¹*z⁻¹) x ≤ ε)
    (hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε)
    (hdz1 : L.commDist (x*z*x⁻¹*z⁻¹) (threeOrbit r z 1) ≤ ε) :
    let D := fun i : Fin 3 => x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹
    (∀ i, L.commDist (D i) x ≤ 13*ε) ∧
    (∀ i, L.commDist (D i) (threeOrbit r z i) ≤ 9*ε) ∧
    (∀ i j, L.commDist (D i) (threeOrbit r z j) ≤ 21*ε) := by
  let d := x*z*x⁻¹*z⁻¹
  let D := fun i : Fin 3 => x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹
  have hclose (i : Fin 3) : L.dist (threeOrbit r d i) (D i) ≤ 4*ε := by
    have he := threeOrbit_commutator_error L r x z (show 0 ≤ 2*ε by linarith) hrx i
    exact he.trans_eq (by ring)
  have hreverse : L.commDist (D 1) z ≤ 5*ε := by
    have he := L.commDist_transport x z (threeOrbit r z 1)
    change L.commDist (D 1) z ≤ _
    linarith
  have hbase (j : Fin 3) : L.commDist d (threeOrbit r z j) ≤ 13*ε := by
    fin_cases j
    · change L.commDist d z ≤ _
      linarith
    · exact hdz1.trans (by linarith)
    · change L.commDist d (r⁻¹*z*r) ≤ _
      rw [← L.commDist_conjugate_left]
      have he := L.commDist_perturb_left (threeOrbit r d 1) (D 1) z
      change L.commDist (r*d*r⁻¹) z ≤ L.commDist (D 1) z +
        2*L.dist (threeOrbit r d 1) (D 1) at he
      change L.commDist (r*d*r⁻¹) z ≤ _
      have hc := hclose 1
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have he := L.commDist_perturb_left (D i) (threeOrbit r d i) x
    rw [L.dist_comm (D i)] at he
    have ho := threeOrbit_commDist_left_le L r d x (show 0 ≤ 2*ε by linarith) hrx i
    have hc := hclose i
    change L.commDist (D i) x ≤ _
    linarith
  · intro i
    have he := L.commDist_perturb_left (D i) (threeOrbit r d i) (threeOrbit r z i)
    rw [L.dist_comm (D i), threeOrbit_commDist_relative L hr, sub_self] at he
    have hc := hclose i
    change L.commDist (D i) (threeOrbit r z i) ≤ _
    change L.commDist (D i) (threeOrbit r z i) ≤ L.commDist d z + 2*L.dist (threeOrbit r d i) (D i) at he
    linarith
  · intro i j
    have he := L.commDist_perturb_left (D i) (threeOrbit r d i) (threeOrbit r z j)
    rw [L.dist_comm (D i), threeOrbit_commDist_relative L hr] at he
    have hc := hclose i
    have hb := hbase (j-i)
    change L.commDist (D i) (threeOrbit r z j) ≤ _
    linarith

end PolyCounterexample.Rigidity
