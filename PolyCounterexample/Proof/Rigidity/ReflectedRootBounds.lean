module

public import PolyCounterexample.Proof.Rigidity.RootOrbitBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Rewrite an inverse-root comparison as a commutation distance. -/
theorem inverse_root_commutator_distance (x z : G) :
    L.dist (x*z⁻¹*x⁻¹*z) (x*z*x⁻¹*z⁻¹)⁻¹ = L.commDist (x*z*x⁻¹*z⁻¹) z := by
  let d := x*z*x⁻¹*z⁻¹
  have hi : x*z⁻¹*x⁻¹*z = z⁻¹*d⁻¹*z := by dsimp [d]; group
  rw [hi]
  have he := L.conjugate_displacement d⁻¹ z⁻¹
  rw [inv_inv, L.commDist_inv_left, L.commDist_inv_right, L.commDist_swap] at he
  exact he

/-- Reflect the root-orbit commutator bounds to the second base element. -/
theorem reflected_root_bounds (r q x z : G) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (hDx : ∀ i : Fin 3, L.commDist (x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹) x ≤ 13*ε)
    (hDdiag : ∀ i : Fin 3, L.commDist (x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹) (threeOrbit r z i) ≤ 9*ε)
    (hDz : ∀ i j : Fin 3, L.commDist (x*threeOrbit r z i*x⁻¹*(threeOrbit r z i)⁻¹) (threeOrbit r z j) ≤ 21*ε) :
    let y := q*x*q
    let E := fun i : Fin 3 => y*threeOrbit r z i*y⁻¹*(threeOrbit r z i)⁻¹
    (∀ i, L.commDist (E i) y ≤ 31*ε) ∧
    (∀ i j, L.commDist (E i) (threeOrbit r z j) ≤ 39*ε) ∧
    (∀ i j, L.commDist (E i) (E j) ≤ 140*ε) := by
  let Z := threeOrbit r z
  let y := q*x*q
  let D := fun i : Fin 3 => x*Z i*x⁻¹*(Z i)⁻¹
  let E := fun i : Fin 3 => y*Z i*y⁻¹*(Z i)⁻¹
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqy : q*y*q = x := by
    change q*(q*x*q)*q = x
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  have hqZ (i : Fin 3) : q*Z i*q = (Z (-i))⁻¹ := by
    change q*threeOrbit r z i*q = _
    rw [threeOrbit_reflection hq hqr, hqz, threeOrbit_inverse]
  have hclose (i : Fin 3) : L.dist (E i) (q*(D (-i))⁻¹*q) ≤ 9*ε := by
    have he := L.dist_conjugate q (E i) (q*(D (-i))⁻¹*q)
    have h1 : q*E i*q⁻¹ = x*(Z (-i))⁻¹*x⁻¹*Z (-i) := by
      change q*(y*Z i*y⁻¹*(Z i)⁻¹)*q⁻¹ = _
      rw [conjugate_group_commutator, hqi, hqy, hqZ, inv_inv]
    have h2 : q*(q*(D (-i))⁻¹*q)*q⁻¹ = (D (-i))⁻¹ := by
      calc
        _ = (q*q)*(D (-i))⁻¹ := by group
        _ = _ := by rw [hq, one_mul]
    rw [h1, h2, inverse_root_commutator_distance] at he
    exact he.symm.trans_le (hDdiag (-i))
  have hEy (i : Fin 3) : L.commDist (E i) y ≤ 31*ε := by
    have hp := L.commDist_perturb_left (E i) (q*(D (-i))⁻¹*q) y
    have he := L.commDist_conjugate (D (-i))⁻¹ x q
    rw [hqi, L.commDist_inv_left] at he
    change L.commDist (q*(D (-i))⁻¹*q) y = L.commDist (D (-i)) x at he
    rw [he] at hp
    have hd := hDx (-i)
    have hc := hclose i
    change L.commDist (E i) y ≤ _
    linarith
  have hEz (i j : Fin 3) : L.commDist (E i) (Z j) ≤ 39*ε := by
    have hp := L.commDist_perturb_left (E i) (q*(D (-i))⁻¹*q) (Z j)
    have he := L.commDist_conjugate_left (D (-i))⁻¹ (Z j) q
    rw [hqi, hqZ, L.commDist_inv_left, L.commDist_inv_right] at he
    rw [he] at hp
    have hd := hDz (-i) (-j)
    have hc := hclose i
    change L.commDist (E i) (Z j) ≤ _
    linarith
  refine ⟨hEy, hEz, ?_⟩
  intro i j
  have he := L.commDist_group_commutator (E i) y (Z j)
  change L.commDist (E i) (E j) ≤ _
  change L.commDist (E i) (E j) ≤ 2*L.commDist (E i) y + 2*L.commDist (E i) (Z j) at he
  linarith [hEy i, hEz i j]

end PolyCounterexample.Rigidity
