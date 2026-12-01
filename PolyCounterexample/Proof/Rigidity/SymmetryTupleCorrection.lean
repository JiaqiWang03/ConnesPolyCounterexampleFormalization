module

public import PolyCounterexample.Proof.Rigidity.FiniteOrderCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis

/-- Correct exactly the two finite-order tests while retaining six symmetries. -/
theorem correct_symmetry_tuple {d : ℕ} [NeZero d] (S : Fin 6 → UnitaryMatrix d)
    (hsq : ∀ j, S j*S j = 1) {η : ℝ} (hη : 0 ≤ η)
    (ht : unitaryLength ((S 3*S 5)^6) ≤ 10*η)
    (hs : unitaryLength ((S 5*S 0)^3) ≤ 6*η) :
    ∃ T : Fin 6 → UnitaryMatrix d,
      (∀ j, T j*T j = 1) ∧ (T 3*T 5)^6 = 1 ∧ (T 5*T 0)^3 = 1 ∧
      (∀ j, unitaryDist (S j) (T j) ≤ 10*η) := by
  have hi (j : Fin 6) : (S j)⁻¹ = S j := (eq_inv_of_mul_eq_one_left (hsq j)).symm
  have hqt : S 5*(S 3*S 5)*S 5 = (S 3*S 5)⁻¹ := by
    simp only [mul_inv_rev, hi, mul_assoc, hsq 5, mul_one]
  have hqs : S 5*(S 5*S 0)*S 5 = (S 5*S 0)⁻¹ := by
    rw [← mul_assoc (S 5) (S 5), hsq 5, one_mul, mul_inv_rev, hi, hi]
  obtain ⟨V,hVpow,hVq,hVdist⟩ := finite_order_correction d (S 3*S 5) (S 5) 6 (Or.inr rfl) (hsq 5) hqt
  obtain ⟨W,hWpow,hWq,hWdist⟩ := finite_order_correction d (S 5*S 0) (S 5) 3 (Or.inl rfl) (hsq 5) hqs
  let T : Fin 6 → UnitaryMatrix d := ![S 5*W,S 1,S 2,V*S 5,S 4,S 5]
  have hT0 : T 0*T 0 = 1 := by
    change (S 5*W)*(S 5*W) = 1
    calc
      _ = (S 5*W*S 5)*W := by group
      _ = 1 := by rw [hWq, inv_mul_cancel]
  have hT3 : T 3*T 3 = 1 := by
    change (V*S 5)*(V*S 5) = 1
    calc
      _ = V*(S 5*V*S 5) := by group
      _ = 1 := by rw [hVq, mul_inv_cancel]
  have hprod6 : T 3*T 5 = V := by
    change (V*S 5)*S 5 = V
    rw [mul_assoc, hsq 5, mul_one]
  have hprod3 : T 5*T 0 = W := by
    change S 5*(S 5*W) = W
    rw [← mul_assoc, hsq 5, one_mul]
  have hd0 : unitaryDist (S 0) (T 0) ≤ 6*η := by
    have he := unitaryDist_mul_left (S 5) (S 5*S 0) W
    rw [← mul_assoc (S 5) (S 5), hsq 5, one_mul] at he
    exact he.trans_le (hWdist.trans hs)
  have hd3 : unitaryDist (S 3) (T 3) ≤ 10*η := by
    have he := unitaryDist_mul_right (S 3*S 5) V (S 5)
    rw [mul_assoc (S 3), hsq 5, mul_one] at he
    exact he.trans_le (hVdist.trans ht)
  refine ⟨T, ?_, by rw [hprod6, hVpow], by rw [hprod3, hWpow], ?_⟩
  · intro j
    fin_cases j
    · exact hT0
    · exact hsq 1
    · exact hsq 2
    · exact hT3
    · exact hsq 4
    · exact hsq 5
  · intro j
    fin_cases j
    · exact hd0.trans (by linarith)
    · change unitaryDist (S 1) (S 1) ≤ _
      rw [unitaryDist_self]; positivity
    · change unitaryDist (S 2) (S 2) ≤ _
      rw [unitaryDist_self]; positivity
    · exact hd3
    · change unitaryDist (S 4) (S 4) ≤ _
      rw [unitaryDist_self]; positivity
    · change unitaryDist (S 5) (S 5) ≤ _
      rw [unitaryDist_self]; positivity

end PolyCounterexample.Rounding
