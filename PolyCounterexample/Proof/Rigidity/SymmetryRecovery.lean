module

public import PolyCounterexample.Proof.Rigidity.GroupCommutatorBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G]

/-- The order-three symmetry relation yields the braid identity. -/
theorem symmetry_braid {s q : G} (hs : s*s = 1) (hq : q*q = 1) (horder : (q*s)^3 = 1) :
    s*q*s = q*s*q := by
  have hsi : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs).symm
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hc : q*s*q*s*q*s = 1 := by simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using horder
  calc
    s*q*s = q⁻¹*(q*s*q*s*q*s)*(s⁻¹*q⁻¹) := by group
    _ = q*s*q := by rw [hc, mul_one, hsi, hqi, ← mul_assoc]

/-- The involutions and order-three relation determine the reflected symmetry dictionary. -/
theorem symmetry_dictionary {s q z : G} (hs : s*s = 1) (hq : q*q = 1)
    (horder : (q*s)^3 = 1) (hqz : q*z*q = z⁻¹) :
    let x := s*z*s
    let y := q*x*q
    let j := q*s*q
    s*x*s = z ∧ s*y*s = y⁻¹ ∧
      j*x*j = x⁻¹ ∧ j*y*j = z⁻¹ ∧ j*z*j = y⁻¹ ∧ j*j = 1 := by
  dsimp only
  have hsi : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs).symm
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hbraid := symmetry_braid hs hq horder
  have h1 : s*(s*z*s)*s = z := by
    calc
      _ = (s*s)*z*(s*s) := by group
      _ = z := by rw [hs, one_mul, mul_one]
  have h2 : s*(q*(s*z*s)*q)*s = (q*(s*z*s)*q)⁻¹ := by
    calc
      _ = (s*q*s)*z*(s*q*s) := by group
      _ = (q*s*q)*z*(q*s*q) := by rw [hbraid]
      _ = q*s*(q*z*q)*s*q := by group
      _ = _ := by rw [hqz]; simp only [mul_inv_rev, hsi, hqi, mul_assoc]
  have h3 : (q*s*q)*(s*z*s)*(q*s*q) = (s*z*s)⁻¹ := by
    calc
      _ = (s*q*s)*(s*z*s)*(s*q*s) := by rw [← hbraid]
      _ = s*q*(s*s)*z*(s*s)*q*s := by group
      _ = s*(q*z*q)*s := by rw [hs]; group
      _ = _ := by rw [hqz]; simp only [mul_inv_rev, hsi, mul_assoc]
  have h4 : (q*s*q)*(q*(s*z*s)*q)*(q*s*q) = z⁻¹ := by
    calc
      _ = q*s*(q*q)*(s*z*s)*(q*q)*s*q := by group
      _ = q*(s*(s*z*s)*s)*q := by rw [hq]; group
      _ = z⁻¹ := by rw [h1, hqz]
  have h5 : (q*s*q)*z*(q*s*q) = (q*(s*z*s)*q)⁻¹ := by
    calc
      _ = q*s*(q*z*q)*s*q := by group
      _ = _ := by rw [hqz]; simp only [mul_inv_rev, hsi, hqi, mul_assoc]
  have hj : (q*s*q)*(q*s*q) = 1 := by
    calc
      _ = q*s*(q*q)*s*q := by group
      _ = q*(s*s)*q := by rw [hq]; group
      _ = 1 := by rw [hs, mul_one, hq]
  exact ⟨h1, h2, h3, h4, h5, hj⟩

/-- Conjugation distributes over a group commutator. -/
theorem conjugate_group_commutator (w a b : G) :
    w*(a*b*a⁻¹*b⁻¹)*w⁻¹ =
      (w*a*w⁻¹)*(w*b*w⁻¹)*(w*a*w⁻¹)⁻¹*(w*b*w⁻¹)⁻¹ := by group

/-- The three norm comparisons at the start of Lemma 5.7. -/
theorem symmetry_recovery_bounds (L : InvariantLength G) {s q z : G}
    (hs : s*s = 1) (hq : q*q = 1) (horder : (q*s)^3 = 1) (hqz : q*z*q = z⁻¹) :
    let x := s*z*s
    let y := q*x*q
    let d := x*z*x⁻¹*z⁻¹
    let c := x*y*x⁻¹*y⁻¹
    L.value (x^5) = L.value (z^5) ∧ L.commDist d z = L.commDist d x ∧
      L.commDist c x ≤ 3 * L.commDist d x := by
  let x := s*z*s
  let y := q*x*q
  let d := x*z*x⁻¹*z⁻¹
  let c := x*y*x⁻¹*y⁻¹
  let j := q*s*q
  let f := j*d*j⁻¹
  have hsi : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs).symm
  have hdic := symmetry_dictionary hs hq horder hqz
  change s*x*s = z ∧ s*y*s = y⁻¹ ∧ j*x*j = x⁻¹ ∧ j*y*j = z⁻¹ ∧
    j*z*j = y⁻¹ ∧ j*j = 1 at hdic
  have hji : j⁻¹ = j := (eq_inv_of_mul_eq_one_left hdic.2.2.2.2.2).symm
  have hsx : s*x*s⁻¹ = z := by rw [hsi]; exact hdic.1
  have hsz : s*z*s⁻¹ = x := by rw [hsi]
  have hjx : j*x*j⁻¹ = x⁻¹ := by rw [hji]; exact hdic.2.2.1
  have hjz : j*z*j⁻¹ = y⁻¹ := by rw [hji]; exact hdic.2.2.2.2.1
  have hsd : s*d*s⁻¹ = d⁻¹ := by
    change s*(x*z*x⁻¹*z⁻¹)*s⁻¹ = _
    rw [conjugate_group_commutator, hsx, hsz]
    dsimp [d]
    group
  have hdz : L.commDist d z = L.commDist d x := by
    have he := L.commDist_conjugate d z s
    rw [hsd, hsz, L.commDist_inv_left] at he
    exact he.symm
  have hfx : L.commDist f x = L.commDist d x := by
    have he := L.commDist_conjugate d x j
    rw [hjx, L.commDist_inv_right] at he
    exact he
  have hfy : L.commDist f y = L.commDist d x := by
    have he := L.commDist_conjugate d z j
    rw [hjz, L.commDist_inv_right, hdz] at he
    exact he
  have hf : f = (x*y)⁻¹*c*(x*y) := by
    change j*(x*z*x⁻¹*z⁻¹)*j⁻¹ = _
    rw [conjugate_group_commutator, hjx, hjz]
    dsimp [c]
    group
  have hcx : L.commDist c x = L.commDist f (y⁻¹*x*y) := by
    have he := L.commDist_conjugate c x (x*y)⁻¹
    have hi : (x*y)⁻¹*c*((x*y)⁻¹)⁻¹ = f := by rw [inv_inv, hf]
    have hj : (x*y)⁻¹*x*((x*y)⁻¹)⁻¹ = y⁻¹*x*y := by group
    rw [hi, hj] at he
    exact he.symm
  refine ⟨?_, hdz, ?_⟩
  · have hp : (s*z*s⁻¹)^5 = s*z^5*s⁻¹ := by
      have he := map_pow (MulAut.conj s) z 5
      exact he.symm
    change L.value (x^5) = _
    rw [← hsz, hp, L.conj]
  · change L.commDist c x ≤ _
    rw [hcx]
    have h1 := L.commDist_mul_right f y⁻¹ x
    have h2 := L.commDist_mul_right f (y⁻¹*x) y
    rw [L.commDist_inv_right, hfx, hfy] at h1
    rw [hfy] at h2
    linarith

end PolyCounterexample.Rigidity
