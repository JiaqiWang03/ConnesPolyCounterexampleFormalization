module

public import PolyCounterexample.Proof.Rigidity.RecoverySymmetries
public import PolyCounterexample.Proof.Rigidity.GroupCommutatorBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- A cyclic-orbit element is as close to its base as the cyclic commutation bound. -/
theorem threeOrbit_displacement (r x : G) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : L.commDist r x ≤ ρ)
    (i : Fin 3) : L.dist (threeOrbit r x i) x ≤ ρ := by
  fin_cases i
  · change L.dist x x ≤ ρ
    rw [L.dist_self]
    exact hρ
  · change L.dist (r*x*r⁻¹) x ≤ _
    rw [L.conjugate_displacement]; exact h
  · change L.dist (r⁻¹*x*r) x ≤ _
    rw [L.inverse_conjugate_displacement, L.conjugate_displacement]; exact h

/-- Taking three-orbits commutes with forming a group commutator. -/
theorem threeOrbit_group_commutator (r x z : G) (i : Fin 3) :
    threeOrbit r (x*z*x⁻¹*z⁻¹) i =
      threeOrbit r x i * threeOrbit r z i * (threeOrbit r x i)⁻¹ * (threeOrbit r z i)⁻¹ := by
  fin_cases i <;> dsimp [threeOrbit] <;> group

/-- Approximate a conjugated orbit commutator by the un-conjugated first entry. -/
theorem threeOrbit_commutator_error (r x z : G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : L.commDist r x ≤ ρ) (i : Fin 3) :
    L.dist (threeOrbit r (x*z*x⁻¹*z⁻¹) i)
      (x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹) ≤ 2*ρ := by
  rw [threeOrbit_group_commutator]
  have he := L.dist_group_commutator (threeOrbit r x i) (threeOrbit r z i) x (threeOrbit r z i)
  rw [L.dist_self] at he
  have hd := threeOrbit_displacement L r x hρ h i
  linarith

/-- Cyclic conjugation adds twice the cyclic commutation error to the left argument. -/
theorem threeOrbit_commDist_left_le (r a x : G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : L.commDist r x ≤ ρ) (i : Fin 3) :
    L.commDist (threeOrbit r a i) x ≤ L.commDist a x + 2*ρ := by
  fin_cases i
  · change L.commDist a x ≤ _
    linarith
  · change L.commDist (r*a*r⁻¹) x ≤ _
    exact (L.commDist_conjugate_left_le a x r).trans (by linarith)
  · change L.commDist (r⁻¹*a*r) x ≤ _
    have he := L.commDist_conjugate_left_le a x r⁻¹
    rw [inv_inv, L.commDist_inv_left] at he
    exact he.trans (by linarith)

/-- Relative commutation in a three-orbit depends only on the index difference. -/
theorem threeOrbit_commDist_relative {r : G} (hr : r^3 = 1) (a b : G) (i j : Fin 3) :
    L.commDist (threeOrbit r a i) (threeOrbit r b j) =
      L.commDist a (threeOrbit r b (j-i)) := by
  have hrr := square_eq_inverse hr
  have hii : r⁻¹*r⁻¹ = r := by rw [← mul_inv_rev, hrr, inv_inv]
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact L.commDist_conjugate_left a b r
  · exact L.commDist_conjugate a b r
  · change L.commDist (r*a*r⁻¹) (r⁻¹*b*r) = L.commDist a (r*b*r⁻¹)
    rw [L.commDist_conjugate_left]
    have hi : r⁻¹*(r⁻¹*b*r)*r = r*b*r⁻¹ := by
      calc
        _ = (r⁻¹*r⁻¹)*b*(r*r) := by group
        _ = _ := by rw [hii, hrr]
    rw [hi]
  · change L.commDist (r⁻¹*a*r) b = L.commDist a (r*b*r⁻¹)
    simpa only [inv_inv] using L.commDist_conjugate_left a b r⁻¹
  · change L.commDist (r⁻¹*a*r) (r*b*r⁻¹) = L.commDist a (r⁻¹*b*r)
    have he := L.commDist_conjugate_left a (r*b*r⁻¹) r⁻¹
    rw [inv_inv] at he
    have hi : r*(r*b*r⁻¹)*r⁻¹ = r⁻¹*b*r := by
      calc
        _ = (r*r)*b*(r⁻¹*r⁻¹) := by group
        _ = _ := by rw [hrr, hii]
    rw [hi] at he
    exact he
  · change L.commDist (r⁻¹*a*r) (r⁻¹*b*r) = L.commDist a b
    simpa only [inv_inv] using L.commDist_conjugate a b r⁻¹

/-- One adjacent commutation bound controls every pair in a root three-orbit. -/
theorem threeOrbit_pair_commutation {r : G} (hr : r^3 = 1) (z : G) {ε : ℝ}
    (hε : 0 ≤ ε) (h : L.commDist z (threeOrbit r z 1) ≤ ε) (i j : Fin 3) :
    L.commDist (threeOrbit r z i) (threeOrbit r z j) ≤ ε := by
  rw [threeOrbit_commDist_relative L hr]
  generalize j-i = k
  fin_cases k
  · change L.dist (z*z) (z*z) ≤ ε
    rw [L.dist_self]; exact hε
  · exact h
  · change L.commDist z (r⁻¹*z*r) ≤ ε
    rw [← L.commDist_conjugate_left, L.commDist_swap]
    exact h

/-- Invariant length is constant on a three-orbit. -/
theorem threeOrbit_value (r a : G) (i : Fin 3) : L.value (threeOrbit r a i) = L.value a := by
  fin_cases i
  · rfl
  · exact L.conj r a
  · change L.value (r⁻¹*a*r) = L.value a
    simpa only [inv_inv] using L.conj r⁻¹ a

/-- Taking powers commutes with forming a three-orbit. -/
theorem threeOrbit_pow (r a : G) (i : Fin 3) (k : ℕ) :
    threeOrbit r (a^k) i = (threeOrbit r a i)^k := by
  fin_cases i
  · rfl
  · exact map_pow (MulAut.conj r) a k
  · have he := map_pow (MulAut.conj r⁻¹) a k
    change r⁻¹*a^k*(r⁻¹)⁻¹ = (r⁻¹*a*(r⁻¹)⁻¹)^k at he
    change r⁻¹*a^k*r = (r⁻¹*a*r)^k
    simpa only [inv_inv] using he

end PolyCounterexample.Rigidity
