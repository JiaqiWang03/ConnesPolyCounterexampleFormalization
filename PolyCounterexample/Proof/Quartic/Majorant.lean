module

public import PolyCounterexample.Spec.QuarticAnalysis
public import ThomGame.Analysis.MatrixChannelEnergy
public import ThomGame.Analysis.MatrixUCPTraceBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

theorem trace_product_square (A B : CMatrix d) :
    (τ ((star A*A)*(B*star B))).re = hsNorm (A*B)^2 := by
  have he : τ ((star A*A)*(B*star B)) = τ (star (A*B)*(A*B)) := by
    rw [star_mul]
    calc
      _ = τ ((star A*A*B)*star B) := by simp only [mul_assoc]
      _ = τ (star B*(star A*A*B)) := normalizedTrace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [he,normalizedTrace_gram,Complex.ofReal_re]

theorem trace_gram_square (A : CMatrix d) :
    (τ ((star A*A)^2)).re = hsNorm (star A*A)^2 := by
  have he := congrArg Complex.re (normalizedTrace_gram (star A*A))
  simpa only [star_mul,star_star,Complex.ofReal_re,pow_two] using he

/-- Lemma A.3, the exact balance-square identity for arbitrary matrices. -/
theorem product_majorant_identity (A B : CMatrix d) :
    (τ (productMajorant A B-star (A*B)*(A*B))).re =
      (1/2 : ℝ)*hsNorm (star A*A-B*star B)^2 := by
  have he := hsNorm_sub_sq (star A*A) (B*star B)
  rw [star_mul,star_star,trace_product_square,hsNorm_mul_star_eq_star_mul] at he
  simp only [productMajorant,normalizedTrace_sub,normalizedTrace_smul,normalizedTrace_add,
    normalizedTrace_gram,Complex.ofReal_re,Complex.sub_re,Complex.mul_re,Complex.add_re,
    trace_gram_square]
  norm_num at *
  linarith

theorem product_majorant_nonnegative (A B : CMatrix d) :
    0 ≤ (τ (productMajorant A B-star (A*B)*(A*B))).re := by
  rw [product_majorant_identity]
  positivity

end PolyCounterexample.Quartic
