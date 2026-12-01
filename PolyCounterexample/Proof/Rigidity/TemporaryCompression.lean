module

public import PolyCounterexample.Proof.Rigidity.RecoverySymmetries
public import PolyCounterexample.Proof.Rigidity.GroupWordBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G]

/-- The exact identities (5.11), with the actual temporary target word. -/
theorem temporary_target_reflections (r q d : G) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) :
    let ell := r*q
    let e := ell*d⁻¹*ell
    let p := d⁻¹*e*d*e⁻¹
    ell*p*ell = p⁻¹ ∧ q*p⁻¹*q = r⁻¹*p*r := by
  let ell := r*q
  let e := ell*d⁻¹*ell
  let p := d⁻¹*e*d*e⁻¹
  have hs : ell*ell = 1 := by
    change (r*q)*(r*q) = 1
    calc
      _ = r*(q*r*q) := by group
      _ = 1 := by rw [hqr, mul_inv_cancel]
  have hi : ell⁻¹ = ell := (eq_inv_of_mul_eq_one_left hs).symm
  have hd : ell*d⁻¹*ell⁻¹ = e := by rw [hi]
  have he : ell*e*ell⁻¹ = d⁻¹ := by
    change ell*(ell*d⁻¹*ell)*ell⁻¹ = d⁻¹
    calc
      _ = (ell*ell)*d⁻¹ := by group
      _ = d⁻¹ := by rw [hs, one_mul]
  have hp : ell*p*ell = p⁻¹ := by
    calc
      _ = ell*(d⁻¹*e*(d⁻¹)⁻¹*e⁻¹)*ell⁻¹ := by rw [hi, inv_inv]
      _ = e*d⁻¹*e⁻¹*(d⁻¹)⁻¹ := by rw [conjugate_group_commutator, hd, he]
      _ = p⁻¹ := by dsimp [p]; group
  have hleft : q*ell = r⁻¹ := by change q*(r*q) = r⁻¹; simpa only [mul_assoc] using hqr
  have hright : ell*q = r := by change (r*q)*q = r; rw [mul_assoc, hq, mul_one]
  refine ⟨hp, ?_⟩
  calc
    q*p⁻¹*q = q*(ell*p*ell)*q := by rw [hp]
    _ = (q*ell)*p*(ell*q) := by group
    _ = r⁻¹*p*r := by rw [hleft, hright]

/-- The reverse compression to the temporary target loses at most 2ε. -/
theorem reverse_temporary_compression (L : InvariantLength G) (r q a z2 z3 p : G)
    (hq : q*q = 1) (hqz : q*z2*q = z3⁻¹) (hqp : q*p⁻¹*q = r⁻¹*p*r)
    {ε : ℝ} (h : L.dist (a*z2*a⁻¹) p ≤ ε) :
    L.dist ((q*a*q)*z3*(q*a*q)⁻¹) (r⁻¹*(a*z2*a⁻¹)*r) ≤ 2*ε := by
  have hi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hz : q*z2⁻¹*q = z3 := by
    have he := congrArg Inv.inv hqz
    simpa only [mul_inv_rev, inv_inv, hi, mul_assoc] using he
  have hid : q*(a*z2*a⁻¹)⁻¹*q⁻¹ = (q*a*q)*z3*(q*a*q)⁻¹ := by
    calc
      _ = (q*a*q⁻¹)*(q*z2⁻¹*q⁻¹)*(q*a*q⁻¹)⁻¹ := by group
      _ = _ := by rw [hi, hz]
  have h1 : L.dist ((q*a*q)*z3*(q*a*q)⁻¹) (r⁻¹*p*r) ≤ ε := by
    have he := L.dist_conjugate q (a*z2*a⁻¹)⁻¹ p⁻¹
    rw [hid, hi, hqp, L.dist_inv] at he
    exact he.trans_le h
  have h2 : L.dist (r⁻¹*p*r) (r⁻¹*(a*z2*a⁻¹)*r) ≤ ε := by
    have he := L.dist_conjugate r⁻¹ p (a*z2*a⁻¹)
    rw [inv_inv, L.dist_comm p] at he
    exact he.trans_le h
  have ht := L.dist_triangle ((q*a*q)*z3*(q*a*q)⁻¹) (r⁻¹*p*r) (r⁻¹*(a*z2*a⁻¹)*r)
  linarith

end PolyCounterexample.Rigidity
