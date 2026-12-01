module

public import PolyCounterexample.Proof.Quartic.ReversalCorrection
public import PolyCounterexample.Proof.Rigidity.FiniteOrderCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

theorem unitaryDist_mul_pair (A B C D : UnitaryMatrix d) :
    unitaryDist (A*B) (C*D) ≤ unitaryDist A C+unitaryDist B D := by
  have h := unitaryDist_triangle (A*B) (C*B) (C*D)
  simpa only [unitaryDist_mul_right,unitaryDist_mul_left] using h

theorem unitaryDist_pow_bound (A B : UnitaryMatrix d) (n : ℕ) :
    unitaryDist (A^n) (B^n) ≤ n*unitaryDist A B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have h := unitaryDist_mul_pair (A^n) A (B^n) B
    push_cast
    nlinarith

/-- The first three equations of A.4 give an exact order-six element reversed
by the unchanged Q, with the original 11e error budget. -/
theorem correct_core_time (T R V Q : UnitaryMatrix d) {e : ℝ}
    (hQ : Q*Q = 1) (hV : V*V = 1)
    (hR : unitaryDist R (T*T) ≤ e) (hTV : unitaryDist V (T*R) ≤ e)
    (hrev : unitaryDist (Q*T) (T⁻¹*Q) ≤ e) :
    ∃ t : UnitaryMatrix d, t^6 = 1 ∧ Q*t*Q = t⁻¹ ∧ unitaryDist T t ≤ 11*e := by
  obtain ⟨T',hTrev,hTdist⟩ := exists_reversal_correction T Q hQ
  have hnear : unitaryDist T T' ≤ e := hTdist.trans hrev
  have hcube : unitaryDist (T^3) V ≤ 2*e := by
    have he : T^3 = T*(T*T) := by simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
    rw [he]
    have h := unitaryDist_triangle (T*(T*T)) (T*R) V
    rw [unitaryDist_mul_left,unitaryDist_comm (T*T) R,unitaryDist_comm (T*R) V] at h
    linarith
  have hcube' : unitaryDist (T'^3) V ≤ 5*e := by
    have hp := unitaryDist_pow_bound T' T 3
    rw [unitaryDist_comm T' T] at hp
    have h := unitaryDist_triangle (T'^3) (T^3) V
    norm_num at hp
    linarith
  have h6 : unitaryLength (T'^6) ≤ 10*e := by
    have h := unitaryDist_mul_pair (T'^3) (T'^3) V V
    rw [hV,← pow_add] at h
    change unitaryLength (T'^6) ≤ unitaryDist (T'^3) V+unitaryDist (T'^3) V at h
    linarith
  obtain ⟨t,ht,hqt,hclose⟩ := Rounding.finite_order_correction d T' Q 6 (Or.inr rfl) hQ hTrev
  refine ⟨t,ht,hqt,?_⟩
  have h := unitaryDist_triangle T T' t
  linarith

theorem quadratic_braid_bound (Q S J : UnitaryMatrix d) {e : ℝ}
    (hQ : Q*Q = 1) (hS : S*S = 1)
    (hJQ : unitaryDist (J*Q) (Q*S) ≤ e) (hJS : unitaryDist (J*S) (S*Q) ≤ e) :
    unitaryLength ((Q*S)^3) ≤ 2*e := by
  have h1 : unitaryDist J (Q*S*Q) ≤ e := by
    have h := unitaryDist_mul_right (J*Q) (Q*S) Q
    rw [mul_assoc J Q Q,hQ,mul_one] at h
    exact h.trans_le hJQ
  have h2 : unitaryDist J (S*Q*S) ≤ e := by
    have h := unitaryDist_mul_right (J*S) (S*Q) S
    rw [mul_assoc J S S,hS,mul_one] at h
    exact h.trans_le hJS
  have ht := unitaryDist_triangle (Q*S*Q) J (S*Q*S)
  rw [unitaryDist_comm (Q*S*Q) J] at ht
  have he : unitaryDist (Q*S*Q) (S*Q*S) = unitaryLength ((Q*S)^3) := by
    rw [unitaryDist_eq_length,mul_inv_rev,mul_inv_rev,
      (eq_inv_of_mul_eq_one_left hQ).symm,(eq_inv_of_mul_eq_one_left hS).symm]
    congr 1
    simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
  rw [he] at ht
  linarith

/-- Correct the two quadratic braid equations to an exact order-three
product, retaining Q and the original 2e displacement for S. -/
theorem correct_core_symmetry (Q S J : UnitaryMatrix d) {e : ℝ}
    (hQ : Q*Q = 1) (hS : S*S = 1)
    (hJQ : unitaryDist (J*Q) (Q*S) ≤ e) (hJS : unitaryDist (J*S) (S*Q) ≤ e) :
    ∃ s : UnitaryMatrix d, s*s = 1 ∧ (Q*s)^3 = 1 ∧ unitaryDist S s ≤ 2*e := by
  have hrev : Q*(Q*S)*Q = (Q*S)⁻¹ := by
    rw [← mul_assoc Q Q S,hQ,one_mul,mul_inv_rev,
      (eq_inv_of_mul_eq_one_left hQ).symm,(eq_inv_of_mul_eq_one_left hS).symm]
  obtain ⟨W,hW,hQW,hnear⟩ := Rounding.finite_order_correction d (Q*S) Q 3 (Or.inl rfl) hQ hrev
  refine ⟨Q*W,?_,?_,?_⟩
  · calc
      (Q*W)*(Q*W) = (Q*W*Q)*W := by group
      _ = 1 := by rw [hQW,inv_mul_cancel]
  · rw [← mul_assoc Q Q W,hQ,one_mul,hW]
  · have he := unitaryDist_mul_left Q (Q*S) W
    rw [← mul_assoc Q Q S,hQ,one_mul] at he
    exact he.trans_le (hnear.trans (quadratic_braid_bound Q S J hQ hS hJQ hJS))

end PolyCounterexample.Quartic
