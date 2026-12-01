module

public import PolyCounterexample.Proof.TwoVariable.ExactPositivity
public import PolyCounterexample.Proof.TwoVariable.EncodingBounds
public import PolyCounterexample.Proof.TwoVariable.EncodingDegree
public import PolyCounterexample.Proof.Algebra.MatrixPolynomialBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis Matrix Quartic
variable {d : ℕ} [NeZero d]
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- The encoded polynomial `G` satisfies the matrix trace lower bound away from the exact corner. -/
theorem G_matrix_lower (A B : CMatrix d) (hA : star A = A) (hB : star B = B)
    (hnA : matrixOpNorm A ≤ 1) (hnB : matrixOpNorm B ≤ 1) :
    -(K:ℝ)*hsNorm (evalPair A B chi) ≤ (τ (evalPair A B G)).re := by
  have hherm : Matrix.IsHermitian A := hA
  have hn := G_exact_nonnegative (roundMatrix A) B (roundMatrix_selfadjoint A) hB
    (roundMatrix_chi_zero hherm B)
  have hb := matrix_polynomial_trace_displacement G G_degree ![A,B] ![roundMatrix A,B]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i; exact roundMatrix_contraction A; exact hnB)
    (show 0 ≤ 2*hsNorm (evalPair A B chi) from mul_nonneg (by norm_num) (hsNorm_nonneg _))
    (by
      intro i
      fin_cases i
      · exact roundMatrix_error hherm B
      · change hsNorm (B-B) ≤ 2*hsNorm (evalPair A B chi)
        rw [sub_self,hsNorm_zero]
        exact mul_nonneg (by norm_num) (hsNorm_nonneg _))
  have hconst := mul_le_mul_of_nonneg_right G_displacement_constant (hsNorm_nonneg (evalPair A B chi))
  have hab : ‖τ (evalPair A B G)-τ (evalPair (roundMatrix A) B G)‖ ≤
      (K:ℝ)*hsNorm (evalPair A B chi) :=
    hb.trans (by convert hconst using 1 <;> ring)
  have hr := (Complex.abs_re_le_norm _).trans hab
  rw [Complex.sub_re] at hr
  have hleft := (abs_le.mp hr).1
  linarith

/-- Expands the trace of `psi` into its exact positive part and displacement term. -/
theorem psi_trace_identity (A B : CMatrix d) (hA : star A = A) (hB : star B = B) :
    (τ (evalPair A B psi)).re =
      81*(1+24*(τ (evalPair A B G)).re+(24*(K:ℝ)*hsNorm (evalPair A B chi))^2) := by
  have hc : star (evalPair A B chi) = evalPair A B chi := by
    rw [← evalPair_star A B hA hB,chi_star]
  have hsq : (τ ((evalPair A B chi)^2)).re = hsNorm (evalPair A B chi)^2 := by
    have he := normalizedTrace_gram (evalPair A B chi)
    rw [hc,← pow_two] at he
    exact congrArg Complex.re he
  have hval : evalPair A B (((24*(K:ℚ)) • chi)^2) =
      (24*(K:ℚ))^2 • (evalPair A B chi)^2 := by rw [map_pow,map_smul,smul_pow]
  simp only [psi,map_smul,map_add,map_one,hval,trace_rat_smul,
    ThomGame.Analysis.normalizedTrace_add,ThomGame.Analysis.normalizedTrace_one]
  have hscalar : (((24*(K:ℚ))^2:ℚ):ℂ) = (((24*(K:ℝ))^2:ℝ):ℂ) := by push_cast; rfl
  rw [hscalar]
  change ((81:ℂ)*(1+(24:ℂ)*τ (evalPair A B G)+
    (((24*(K:ℝ))^2:ℝ):ℂ)*τ ((evalPair A B chi)^2))).re = _
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,show (81:ℂ).re = 81 by norm_num,show (81:ℂ).im = 0 by norm_num,
    show (24:ℂ).re = 24 by norm_num,show (24:ℂ).im = 0 by norm_num,zero_mul,sub_zero,hsq]
  ring

/-- The two-variable polynomial `psi` has strictly positive normalized trace at selfadjoint
contractions. -/
theorem psi_matrix_positive (A B : CMatrix d) (hA : star A = A) (hB : star B = B)
    (hnA : matrixOpNorm A ≤ 1) (hnB : matrixOpNorm B ≤ 1) :
    (243/4:ℝ) ≤ (τ (evalPair A B psi)).re := by
  rw [psi_trace_identity A B hA hB]
  have h := G_matrix_lower A B hA hB hnA hnB
  nlinarith [sq_nonneg (24*(K:ℝ)*hsNorm (evalPair A B chi)-(1/2:ℝ))]

end PolyCounterexample.TwoVariable
