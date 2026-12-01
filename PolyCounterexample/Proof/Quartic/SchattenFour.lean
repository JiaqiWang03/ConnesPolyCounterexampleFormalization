module

public import PolyCounterexample.Proof.Quartic.Majorant
public import ThomGame.Analysis.MatrixPolarOrthogonalPairing
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

theorem schattenFour_nonnegative (A : CMatrix d) : 0 ≤ schattenFour A := Real.sqrt_nonneg _

theorem schattenFour_square (A : CMatrix d) : schattenFour A^2 = hsNorm (star A*A) :=
  Real.sq_sqrt (hsNorm_nonneg _)

theorem hsNorm_product_four (A B : CMatrix d) :
    hsNorm (A*B) ≤ schattenFour A*schattenFour B := by
  have he : hsNorm (A*B)^2 ≤ hsNorm (star A*A)*hsNorm (star B*B) := by
    rw [← trace_product_square]
    have hc := norm_normalizedTrace_pairing_le (star A*A) (B*star B)
    rw [star_mul,star_star,hsNorm_mul_star_eq_star_mul] at hc
    exact (Complex.re_le_norm _).trans hc
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (schattenFour_nonnegative _) (schattenFour_nonnegative _))).mp
  simpa only [mul_pow,schattenFour_square] using he

theorem trace_pairing (A B : CMatrix d) : ‖τ (A*B)‖ ≤ hsNorm A*hsNorm B := by
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,hsNorm_conjTranspose]
    using norm_normalizedTrace_pairing_le (star A) B

/-- The normalized trace of four factors is bounded by the product of their fourth norms. -/
theorem trace_product_four (A B C D : CMatrix d) :
    ‖τ (A*B*C*D)‖ ≤ schattenFour A*schattenFour B*schattenFour C*schattenFour D := by
  calc
    _ = ‖τ ((A*B)*(C*D))‖ := by rw [mul_assoc]
    _ ≤ hsNorm (A*B)*hsNorm (C*D) := trace_pairing _ _
    _ ≤ (schattenFour A*schattenFour B)*(schattenFour C*schattenFour D) :=
      mul_le_mul (hsNorm_product_four _ _) (hsNorm_product_four _ _) (hsNorm_nonneg _)
        (mul_nonneg (schattenFour_nonnegative _) (schattenFour_nonnegative _))
    _ = _ := by ring

theorem trace_four_rotate (A B C D : CMatrix d) : τ (A*B*C*D) = τ (B*C*D*A) := by
  calc
    _ = τ (A*(B*C*D)) := by simp only [mul_assoc]
    _ = _ := normalizedTrace_mul_comm _ _

theorem hsNorm_right_contraction (A B : CMatrix d) (hB : matrixOpNorm B ≤ 1) : hsNorm (A*B) ≤ hsNorm A := by
  exact (hsNorm_mul_le_right A B).trans (by nlinarith [hsNorm_nonneg A])

theorem trace_four_one_error (A B C D : CMatrix d) {α : ℝ} (hA : hsNorm A ≤ α)
    (hB : matrixOpNorm B ≤ 1) (hC : matrixOpNorm C ≤ 1) (hD : matrixOpNorm D ≤ 1) :
    ‖τ (A*B*C*D)‖ ≤ α :=
  (norm_normalizedTrace_le_hsNorm _).trans
    ((hsNorm_right_contraction _ D hD).trans ((hsNorm_right_contraction _ C hC).trans
      ((hsNorm_right_contraction _ B hB).trans hA)))

theorem trace_four_two_adjacent (A B C D : CMatrix d) {α : ℝ} (hα : 0 ≤ α)
    (hA : hsNorm A ≤ α) (hB : hsNorm B ≤ α) (hC : matrixOpNorm C ≤ 1) (hD : matrixOpNorm D ≤ 1) :
    ‖τ (A*B*C*D)‖ ≤ α^2 := by
  have hB' := (hsNorm_right_contraction _ D hD).trans ((hsNorm_right_contraction B C hC).trans hB)
  calc
    _ = ‖τ (A*(B*C*D))‖ := by simp only [mul_assoc]
    _ ≤ hsNorm A*hsNorm (B*C*D) := trace_pairing _ _
    _ ≤ α^2 := by simpa only [pow_two] using mul_le_mul hA hB' (hsNorm_nonneg _) hα

theorem trace_four_two_alternating (A B C D : CMatrix d) {α : ℝ} (hα : 0 ≤ α)
    (hA : hsNorm A ≤ α) (hB : matrixOpNorm B ≤ 1) (hC : hsNorm C ≤ α) (hD : matrixOpNorm D ≤ 1) :
    ‖τ (A*B*C*D)‖ ≤ α^2 := by
  calc
    _ = ‖τ ((A*B)*(C*D))‖ := by rw [mul_assoc]
    _ ≤ hsNorm (A*B)*hsNorm (C*D) := trace_pairing _ _
    _ ≤ α^2 := by
      simpa only [pow_two] using mul_le_mul ((hsNorm_right_contraction _ _ hB).trans hA)
        ((hsNorm_right_contraction _ _ hD).trans hC) (hsNorm_nonneg _) hα

theorem trace_four_three_errors (A B C D : CMatrix d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : schattenFour A ≤ β) (hB : schattenFour B ≤ β) (hC : hsNorm C ≤ α)
    (hD : matrixOpNorm D ≤ 1) : ‖τ (A*B*C*D)‖ ≤ α*β^2 := by
  have hab : hsNorm (A*B) ≤ β^2 :=
    (hsNorm_product_four A B).trans (by simpa only [pow_two] using mul_le_mul hA hB (schattenFour_nonnegative _) hβ)
  calc
    _ = ‖τ ((A*B)*(C*D))‖ := by rw [mul_assoc]
    _ ≤ hsNorm (A*B)*hsNorm (C*D) := trace_pairing _ _
    _ ≤ β^2*α := mul_le_mul hab ((hsNorm_right_contraction _ _ hD).trans hC) (hsNorm_nonneg _) (sq_nonneg _)
    _ = _ := mul_comm _ _

end PolyCounterexample.Quartic
