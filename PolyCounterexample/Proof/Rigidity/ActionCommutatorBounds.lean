module

public import PolyCounterexample.Proof.Rigidity.OrbitControl
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- A right-invariance identity for the crossed group commutator. -/
theorem invariant_crossing_distance (a b q : G) :
    L.dist q (a*b*a⁻¹*b⁻¹) = L.dist (a*b) (q*b*a) := by
  have hi : q*b*a*(a⁻¹*b⁻¹) = q := by group
  simpa only [hi, ← mul_assoc, L.dist_comm] using
    L.dist_mul_right (a*b) (q*b*a) (a⁻¹*b⁻¹)

/-- The six actions commute with both x and y within 18ε in Lemma 5.6. -/
theorem action_commutator_bounds (r q a x : G) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : q*q = 1) (hqr : q*r*q = r⁻¹)
    (hrx : L.commDist r x ≤ 2*ε) (hax : L.commDist a x ≤ ε)
    (hcross : L.dist (a*(r*a*r⁻¹)) ((q*a*q)*(r*a*r⁻¹)*a) ≤ ε) :
    (∀ i : Fin 3, L.commDist (threeOrbit r a i) x ≤ 18*ε) ∧
    (∀ i : Fin 3, L.commDist (threeOrbit r (q*a*q) i) x ≤ 18*ε) ∧
    (∀ i : Fin 3, L.commDist (threeOrbit r a i) (q*x*q) ≤ 18*ε) ∧
    (∀ i : Fin 3, L.commDist (threeOrbit r (q*a*q) i) (q*x*q) ≤ 18*ε) := by
  let b := q*a*q
  have hA (i : Fin 3) : L.commDist (threeOrbit r a i) x ≤ 5*ε := by
    have he := threeOrbit_commDist_left_le L r a x (show 0 ≤ 2*ε by linarith) hrx i
    linarith
  have hb : L.commDist b x ≤ 14*ε := by
    have hd : L.dist b (a*(r*a*r⁻¹)*a⁻¹*(r*a*r⁻¹)⁻¹) ≤ ε := by
      rw [invariant_crossing_distance]; exact hcross
    have hg := L.commDist_group_commutator x a (r*a*r⁻¹)
    rw [L.commDist_swap x a, L.commDist_swap x (r*a*r⁻¹)] at hg
    have hp := L.commDist_perturb_left b (a*(r*a*r⁻¹)*a⁻¹*(r*a*r⁻¹)⁻¹) x
    rw [L.commDist_swap (a*(r*a*r⁻¹)*a⁻¹*(r*a*r⁻¹)⁻¹) x] at hp
    have ha' : L.commDist (r*a*r⁻¹) x ≤ 5*ε := hA 1
    linarith
  have hB (i : Fin 3) : L.commDist (threeOrbit r b i) x ≤ 18*ε := by
    have he := threeOrbit_commDist_left_le L r b x (show 0 ≤ 2*ε by linarith) hrx i
    linarith
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqb : q*b*q = a := by
    change q*(q*a*q)*q = a
    calc
      _ = (q*q)*a*(q*q) := by group
      _ = a := by rw [hq, one_mul, mul_one]
  have hqx : q*(q*x*q)*q = x := by
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  refine ⟨fun i => (hA i).trans (by linarith), hB, ?_, ?_⟩
  · intro i
    have he := L.commDist_conjugate (threeOrbit r a i) (q*x*q) q
    rw [hqi, hqx, threeOrbit_reflection hq hqr] at he
    exact he.symm.trans_le (hB (-i))
  · intro i
    have he := L.commDist_conjugate (threeOrbit r b i) (q*x*q) q
    rw [hqi, hqx, threeOrbit_reflection hq hqr, hqb] at he
    exact he.symm.trans_le ((hA (-i)).trans (by linarith))

end PolyCounterexample.Rigidity
