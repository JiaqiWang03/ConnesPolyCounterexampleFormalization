module

public import PolyCounterexample.Proof.Rigidity.ReflectedRootBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Distance between conjugated pairs is controlled by the entrywise distances. -/
theorem dist_conjugated_pair (a b c d : G) :
    L.dist (a*b*a⁻¹) (c*d*c⁻¹) ≤ 2*L.dist a c + L.dist b d := by
  have h1 := L.dist_mul_mul a b c d
  have h2 := L.dist_mul_mul (a*b) a⁻¹ (c*d) c⁻¹
  rw [L.dist_inv] at h2
  linarith

/-- Conjugating a commutator adds the conjugation displacements of its entries. -/
theorem conjugated_commutator_error (w x z u v : G) :
    L.dist (w*(x*z*x⁻¹*z⁻¹)*w⁻¹) (u*v*u⁻¹*v⁻¹) ≤
      2*L.dist (w*x*w⁻¹) u + 2*L.dist (w*z*w⁻¹) v := by
  rw [PolyCounterexample.Rigidity.conjugate_group_commutator]
  exact L.dist_group_commutator _ _ _ _

/-- Commutation distance is subadditive in a product on the left. -/
theorem commDist_mul_left (a b c : G) :
    L.commDist (a*b) c ≤ L.commDist a c + L.commDist b c := by
  simpa only [L.commDist_swap] using L.commDist_mul_right c a b

end PolyCounterexample.Certificate.InvariantLength

namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Reflection preserves cyclic commutation distance. -/
theorem reflected_cyclic_commDist (r q x : G) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) :
    L.commDist r (q*x*q) = L.commDist r x := by
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have he := L.commDist_conjugate r (q*x*q) q
  have hx : q*(q*x*q)*q = x := by
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  rw [hqi, hqr, hx, L.commDist_inv_left] at he
  exact he.symm

/-- Cycling a root commutator costs twice the cyclic commutation error. -/
theorem cyclic_root_transport (r x z : G) (hr : r^3 = 1) (i : Fin 3) :
    L.dist (r*(x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹)*r⁻¹)
      (x*threeOrbit r z (i+1)*x⁻¹*(threeOrbit r z (i+1))⁻¹) ≤ 2*L.commDist r x := by
  have he := L.conjugated_commutator_error r x (threeOrbit r z i) x (threeOrbit r z (i+1))
  rw [threeOrbit_cycle hr, L.dist_self, L.conjugate_displacement] at he
  simpa only [mul_zero, add_zero] using he

/-- The original 11ε seed comparison, and its 27ε cyclic transport. -/
theorem temporary_target_seed (r q x z p12 : G) {ε : ℝ}
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (hrx : L.commDist r x ≤ 2*ε)
    (hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε)
    (hp : L.dist p12
      ((x*z*x⁻¹*z⁻¹)⁻¹*((r*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(r*q))*(x*z*x⁻¹*z⁻¹)*
        ((r*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(r*q))⁻¹) ≤ ε) :
    let y := q*x*q
    let D := fun i : Fin 3 => x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹
    let E := fun i : Fin 3 => y*threeOrbit r z i*y⁻¹*(threeOrbit r z i)⁻¹
    L.dist p12 ((D 0)⁻¹*E 1*D 0*(E 1)⁻¹) ≤ 11*ε ∧
    L.dist (r*p12*r⁻¹) ((D 1)⁻¹*E 2*D 1*(E 2)⁻¹) ≤ 27*ε := by
  let y := q*x*q
  let D := fun i : Fin 3 => x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹
  let E := fun i : Fin 3 => y*threeOrbit r z i*y⁻¹*(threeOrbit r z i)⁻¹
  let d := D 0
  let et := (r*q)*d⁻¹*(r*q)
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hx : q*y*q = x := by
    change q*(q*x*q)*q = x
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  have hbase : L.dist (q*d⁻¹*q) (E 0) ≤ ε := by
    have he := L.dist_conjugate q (E 0) (q*d⁻¹*q)
    have h1 : q*E 0*q⁻¹ = x*z⁻¹*x⁻¹*z := by
      change q*(y*z*y⁻¹*z⁻¹)*q⁻¹ = _
      rw [conjugate_group_commutator, hqi, hx, hqz, inv_inv]
    have h2 : q*(q*d⁻¹*q)*q⁻¹ = d⁻¹ := by
      calc
        _ = (q*q)*d⁻¹ := by group
        _ = _ := by rw [hq, one_mul]
    rw [h1, h2] at he
    change L.dist (x*z⁻¹*x⁻¹*z) (x*z*x⁻¹*z⁻¹)⁻¹ = _ at he
    rw [inverse_root_commutator_distance, L.dist_comm (E 0)] at he
    exact he.symm.trans_le hdz
  have hry : L.commDist r y ≤ 2*ε := by
    rw [reflected_cyclic_commDist L r q x hq hqr]
    exact hrx
  have hecycle : L.dist (r*E 0*r⁻¹) (E 1) ≤ 4*ε := by
    exact (cyclic_root_transport L r y z hr 0).trans (by linarith)
  have het : et = r*(q*d⁻¹*q)*r⁻¹ := by
    have hi : q*r⁻¹ = r*q := by
      calc
        q*r⁻¹ = q*(q*r*q) := by rw [hqr]
        _ = (q*q)*r*q := by group
        _ = r*q := by rw [hq, one_mul]
    change (r*q)*d⁻¹*(r*q) = _
    calc
      _ = (r*q)*d⁻¹*(q*r⁻¹) := by rw [hi]
      _ = _ := by group
  have heclose : L.dist et (E 1) ≤ 5*ε := by
    rw [het]
    have h1 := L.dist_triangle (r*(q*d⁻¹*q)*r⁻¹) (r*E 0*r⁻¹) (E 1)
    rw [L.dist_conjugate] at h1
    linarith
  have hseed : L.dist p12 (d⁻¹*E 1*d*(E 1)⁻¹) ≤ 11*ε := by
    have he := L.dist_group_commutator d⁻¹ et d⁻¹ (E 1)
    rw [inv_inv, L.dist_self] at he
    have ht := L.dist_triangle p12 (d⁻¹*et*d*et⁻¹) (d⁻¹*E 1*d*(E 1)⁻¹)
    change L.dist p12 (d⁻¹*et*d*et⁻¹) ≤ ε at hp
    linarith
  refine ⟨hseed, ?_⟩
  have hdcycle : L.dist (r*d*r⁻¹) (D 1) ≤ 4*ε :=
    (cyclic_root_transport L r x z hr 0).trans (by linarith)
  have hecycle2 : L.dist (r*E 1*r⁻¹) (E 2) ≤ 4*ε :=
    (cyclic_root_transport L r y z hr 1).trans (by linarith)
  have hb := L.conjugated_commutator_error r d⁻¹ (E 1) (D 1)⁻¹ (E 2)
  have hi : r*d⁻¹*r⁻¹ = (r*d*r⁻¹)⁻¹ := by group
  simp only [inv_inv, hi, L.dist_inv] at hb
  have ht := L.dist_triangle (r*p12*r⁻¹) (r*(d⁻¹*E 1*d*(E 1)⁻¹)*r⁻¹)
    ((D 1)⁻¹*E 2*D 1*(E 2)⁻¹)
  rw [L.dist_conjugate] at ht
  change L.dist (r*p12*r⁻¹) ((D 1)⁻¹*E 2*D 1*(E 2)⁻¹) ≤ _
  linarith

end PolyCounterexample.Rigidity
