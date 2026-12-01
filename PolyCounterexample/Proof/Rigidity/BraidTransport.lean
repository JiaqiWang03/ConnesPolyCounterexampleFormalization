module

public import PolyCounterexample.Proof.Rigidity.GroupWordBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- The nine local comparisons from which the braid relation is recovered. -/
structure BraidSeeds (a b p q r s : G) (ε : ℝ) : Prop where
  ap : L.dist (a*p*a⁻¹) p ≤ ε
  aq : L.dist (a*q*a⁻¹) (p*q) ≤ ε
  bp : L.dist (b⁻¹*p*b) (q⁻¹*p) ≤ 2*ε
  as_ : L.dist (a*s*a⁻¹) s ≤ ε
  bs : L.dist (b⁻¹*s*b) (r*s) ≤ 2*ε
  ar : L.dist (a*r*a⁻¹) (s⁻¹*r) ≤ ε
  sr : L.dist (s⁻¹*r*s) r ≤ ε
  acomm : L.dist a (p*s*p⁻¹*s⁻¹) ≤ ε
  qr : L.dist (q⁻¹*r*q*r⁻¹) b⁻¹ ≤ 2*ε

/-- The nine short word comparisons yield the original 27ε braid bound. -/
theorem braid_of_seeds (a b p q r s : G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : BraidSeeds L a b p q r s ε) :
    L.dist (a*b⁻¹*a) (b⁻¹*a*b⁻¹) ≤ 27*ε := by
  let w := a*b⁻¹*a
  have hwp : L.dist (w*p*w⁻¹) q⁻¹ ≤ 5*ε := by
    have h1 : L.dist (w*p*w⁻¹) (a*(b⁻¹*p*b)*a⁻¹) ≤ ε := by
      have hid : w*p*w⁻¹ = (a*b⁻¹)*(a*p*a⁻¹)*(a*b⁻¹)⁻¹ := by dsimp [w]; group
      have hj : a*(b⁻¹*p*b)*a⁻¹ = (a*b⁻¹)*p*(a*b⁻¹)⁻¹ := by group
      rw [hid, hj, L.dist_conjugate]
      exact h.ap
    have h2 : L.dist (a*(b⁻¹*p*b)*a⁻¹) (a*(q⁻¹*p)*a⁻¹) ≤ 2*ε := by
      rw [L.dist_conjugate]; exact h.bp
    have h3 : L.dist (a*(q⁻¹*p)*a⁻¹) q⁻¹ ≤ 2*ε := by
      have he := L.dist_mul_mul (a*q*a⁻¹)⁻¹ (a*p*a⁻¹) (p*q)⁻¹ p
      rw [L.dist_inv] at he
      have hi : (a*q*a⁻¹)⁻¹*(a*p*a⁻¹) = a*(q⁻¹*p)*a⁻¹ := by group
      have hj : (p*q)⁻¹*p = q⁻¹ := by group
      rw [hi, hj] at he
      linarith [h.aq, h.ap]
    have ht1 := L.dist_triangle (w*p*w⁻¹) (a*(b⁻¹*p*b)*a⁻¹) (a*(q⁻¹*p)*a⁻¹)
    have ht2 := L.dist_triangle (w*p*w⁻¹) (a*(q⁻¹*p)*a⁻¹) q⁻¹
    linarith
  have hws : L.dist (w*s*w⁻¹) r ≤ 6*ε := by
    have h1 : L.dist (w*s*w⁻¹) (a*(b⁻¹*s*b)*a⁻¹) ≤ ε := by
      have hi : w*s*w⁻¹ = (a*b⁻¹)*(a*s*a⁻¹)*(a*b⁻¹)⁻¹ := by dsimp [w]; group
      have hj : a*(b⁻¹*s*b)*a⁻¹ = (a*b⁻¹)*s*(a*b⁻¹)⁻¹ := by group
      rw [hi, hj, L.dist_conjugate]; exact h.as_
    have h2 : L.dist (a*(b⁻¹*s*b)*a⁻¹) (a*(r*s)*a⁻¹) ≤ 2*ε := by
      rw [L.dist_conjugate]; exact h.bs
    have h3 : L.dist (a*(r*s)*a⁻¹) (s⁻¹*r*s) ≤ 2*ε := by
      have he := L.dist_mul_mul (a*r*a⁻¹) (a*s*a⁻¹) (s⁻¹*r) s
      have hi : (a*r*a⁻¹)*(a*s*a⁻¹) = a*(r*s)*a⁻¹ := by group
      rw [hi] at he
      linarith [h.ar, h.as_]
    have ht1 := L.dist_triangle (w*s*w⁻¹) (a*(b⁻¹*s*b)*a⁻¹) (a*(r*s)*a⁻¹)
    have ht2 := L.dist_triangle (w*s*w⁻¹) (a*(r*s)*a⁻¹) (s⁻¹*r*s)
    have ht3 := L.dist_triangle (w*s*w⁻¹) (s⁻¹*r*s) r
    linarith [h.sr]
  have hwa : L.dist (w*a*w⁻¹) b⁻¹ ≤ 25*ε := by
    have h1 : L.dist (w*a*w⁻¹) (w*(p*s*p⁻¹*s⁻¹)*w⁻¹) ≤ ε := by
      rw [L.dist_conjugate]; exact h.acomm
    have h2 := L.dist_group_commutator (w*p*w⁻¹) (w*s*w⁻¹) q⁻¹ r
    have hi : (w*p*w⁻¹)*(w*s*w⁻¹)*(w*p*w⁻¹)⁻¹*(w*s*w⁻¹)⁻¹ =
        w*(p*s*p⁻¹*s⁻¹)*w⁻¹ := by group
    rw [hi, inv_inv] at h2
    have ht1 := L.dist_triangle (w*a*w⁻¹) (w*(p*s*p⁻¹*s⁻¹)*w⁻¹) (q⁻¹*r*q*r⁻¹)
    have ht2 := L.dist_triangle (w*a*w⁻¹) (q⁻¹*r*q*r⁻¹) b⁻¹
    linarith [h.qr]
  have hi : L.dist (w*a*w⁻¹) b⁻¹ = L.dist w (b⁻¹*a*b⁻¹) := by
    have he := L.dist_mul_right (w*a*w⁻¹) b⁻¹ (w*a⁻¹)
    have h1 : w*a*w⁻¹*(w*a⁻¹) = w := by group
    have h2 : b⁻¹*(w*a⁻¹) = b⁻¹*a*b⁻¹ := by dsimp [w]; group
    rw [h1, h2] at he
    exact he.symm
  rw [hi] at hwa
  exact hwa.trans (by linarith)

end PolyCounterexample.Rigidity
