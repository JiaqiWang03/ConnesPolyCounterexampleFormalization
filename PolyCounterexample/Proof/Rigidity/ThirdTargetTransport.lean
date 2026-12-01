module

public import PolyCounterexample.Proof.Rigidity.TargetTransportBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Transport of the seed to the third prescribed target, with the original 329ε. -/
theorem third_target_transport (K x y z1 z2 z3 u21 u31 p12 : G) {ε : ℝ}
    (hKx : L.commDist K x ≤ 36*ε) (hKy : L.commDist K y ≤ 36*ε)
    (hKz1 : L.dist (K*z1*K⁻¹) z1 ≤ 2*ε)
    (hKz2 : L.dist (K*z2*K⁻¹) z3 ≤ 2*ε)
    (hKu : L.dist (K*u21*K⁻¹) u31 ≤ 5*ε)
    (hback : L.dist (u21*z1*u21⁻¹) p12 ≤ 2*ε)
    (hseed : L.dist p12
      ((x*z1*x⁻¹*z1⁻¹)⁻¹*(y*z2*y⁻¹*z2⁻¹)*(x*z1*x⁻¹*z1⁻¹)*(y*z2*y⁻¹*z2⁻¹)⁻¹) ≤ 11*ε) :
    L.dist (u31*z1*u31⁻¹)
      ((x*z1*x⁻¹*z1⁻¹)⁻¹*(y*z3*y⁻¹*z3⁻¹)*(x*z1*x⁻¹*z1⁻¹)*(y*z3*y⁻¹*z3⁻¹)⁻¹) ≤ 329*ε := by
  let d1 := x*z1*x⁻¹*z1⁻¹
  let e2 := y*z2*y⁻¹*z2⁻¹
  let e3 := y*z3*y⁻¹*z3⁻¹
  let pi12 := d1⁻¹*e2*d1*e2⁻¹
  let pi13 := d1⁻¹*e3*d1*e3⁻¹
  let p13 := u31*z1*u31⁻¹
  have hd : L.dist (K*d1*K⁻¹) d1 ≤ 76*ε := by
    have he := L.conjugated_commutator_error K x z1 x z1
    rw [L.conjugate_displacement x K] at he
    change L.dist (K*d1*K⁻¹) d1 ≤ _ at he ⊢
    linarith
  have he : L.dist (K*e2*K⁻¹) e3 ≤ 76*ε := by
    have hb := L.conjugated_commutator_error K y z2 y z3
    rw [L.conjugate_displacement y K] at hb
    change L.dist (K*e2*K⁻¹) e3 ≤ _ at hb ⊢
    linarith
  have hpi : L.dist (K*pi12*K⁻¹) pi13 ≤ 304*ε := by
    have hb := L.conjugated_commutator_error K d1⁻¹ e2 d1⁻¹ e3
    have hi : K*d1⁻¹*K⁻¹ = (K*d1*K⁻¹)⁻¹ := by group
    simp only [inv_inv, hi, L.dist_inv] at hb
    change L.dist (K*pi12*K⁻¹) pi13 ≤ _ at hb ⊢
    linarith
  have hKp : L.dist (K*p12*K⁻¹) p13 ≤ 14*ε := by
    have h1 := L.dist_conjugated_pair (K*u21*K⁻¹) (K*z1*K⁻¹) u31 z1
    have hi : (K*u21*K⁻¹)*(K*z1*K⁻¹)*(K*u21*K⁻¹)⁻¹ = K*(u21*z1*u21⁻¹)*K⁻¹ := by group
    rw [hi] at h1
    have ht := L.dist_triangle (K*p12*K⁻¹) (K*(u21*z1*u21⁻¹)*K⁻¹) p13
    rw [L.dist_conjugate, L.dist_comm p12] at ht
    change L.dist (K*p12*K⁻¹) p13 ≤ _
    change L.dist (K*(u21*z1*u21⁻¹)*K⁻¹) p13 ≤ _ at h1
    linarith
  have h1 := L.dist_triangle p13 (K*p12*K⁻¹) (K*pi12*K⁻¹)
  rw [L.dist_comm p13 (K*p12*K⁻¹), L.dist_conjugate] at h1
  have h2 := L.dist_triangle p13 (K*pi12*K⁻¹) pi13
  change L.dist p12 pi12 ≤ 11*ε at hseed
  change L.dist p13 pi13 ≤ _
  linarith

/-- Two opposite compressions to the same target transport the root through K. -/
theorem root_transport_of_compressions (u v z2 z3 p : G) {ε : ℝ}
    (hv : L.dist (v*z2*v⁻¹) p ≤ ε) (hu : u*z3*u⁻¹ = p) :
    L.dist ((u⁻¹*v)*z2*(u⁻¹*v)⁻¹) z3 ≤ ε := by
  have he := L.dist_conjugate u⁻¹ (v*z2*v⁻¹) p
  have h1 : u⁻¹*(v*z2*v⁻¹)*(u⁻¹)⁻¹ = (u⁻¹*v)*z2*(u⁻¹*v)⁻¹ := by group
  have h2 : u⁻¹*p*(u⁻¹)⁻¹ = z3 := by rw [← hu]; group
  rw [h1, h2] at he
  exact he.trans_le hv

end PolyCounterexample.Rigidity
