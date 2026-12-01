module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The normalized Laplacian associated with three averaged operators. -/
def threeAverageLaplacian (P Q R : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 6 : ℝ) • ((1 - P) + (1 - Q) + (1 - R))

/-- The residual quadratic polynomial associated with a pair of operators. -/
def pairResidual (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 - P) + (1 - Q)) * ((1 - P) + (1 - Q)) - (17 / 32 : ℝ) • ((1 - P) + (1 - Q))

/-- The exact noncommutative identity (3.9). No projection or commutation
assumptions on the three operators enter this algebraic expansion. -/
theorem three_average_identity (P Q R : H →L[ℂ] H) :
    (36 : ℝ) • (threeAverageLaplacian P Q R * threeAverageLaplacian P Q R -
      (1 / 96 : ℝ) • threeAverageLaplacian P Q R) =
      (pairResidual P Q + pairResidual P R + pairResidual Q R) -
        ((P * P - P) + (Q * Q - Q) + (R * R - R)) := by
  simp only [threeAverageLaplacian, pairResidual, smul_mul_assoc, mul_smul_comm,
    smul_smul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    smul_add, smul_sub]
  module

/-- The real quadratic form associated with an operator at a vector. -/
def quadraticReal (x : H) (T : H →L[ℂ] H) : ℝ := (inner ℂ x (T x)).re

@[simp] theorem quadraticReal_add (x : H) (S T : H →L[ℂ] H) :
    quadraticReal x (S + T) = quadraticReal x S + quadraticReal x T := by
  simp [quadraticReal, inner_add_right]

@[simp] theorem quadraticReal_sub (x : H) (S T : H →L[ℂ] H) :
    quadraticReal x (S - T) = quadraticReal x S - quadraticReal x T := by
  simp [quadraticReal, inner_sub_right]

@[simp] theorem quadraticReal_smul (x : H) (c : ℝ) (T : H →L[ℂ] H) :
    quadraticReal x (c • T) = c * quadraticReal x T := by
  simp only [quadraticReal, smul_apply, ← Complex.coe_smul, inner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem quadraticReal_bound (x : H) (hx : ‖x‖ ≤ 1) (T : H →L[ℂ] H) (η : ℝ)
    (hT : ‖T x‖ ≤ η) : |quadraticReal x T| ≤ η := by
  calc
    _ ≤ ‖inner ℂ x (T x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ 1 * η := mul_le_mul hx hT (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

theorem three_average_spectral (P Q R : H →L[ℂ] H) (x : H) (hx : ‖x‖ ≤ 1)
    (B η : ℝ)
    (hPQ : -B ≤ quadraticReal x (pairResidual P Q))
    (hPR : -B ≤ quadraticReal x (pairResidual P R))
    (hQR : -B ≤ quadraticReal x (pairResidual Q R))
    (hP : ‖(P * P - P) x‖ ≤ η) (hQ : ‖(Q * Q - Q) x‖ ≤ η)
    (hR : ‖(R * R - R) x‖ ≤ η) :
    -(B + η) / 12 ≤ quadraticReal x
      (threeAverageLaplacian P Q R * threeAverageLaplacian P Q R -
        (1 / 96 : ℝ) • threeAverageLaplacian P Q R) := by
  have hi := congrArg (quadraticReal x) (three_average_identity P Q R)
  simp only [quadraticReal_add, quadraticReal_sub, quadraticReal_smul] at hi
  have hp := (abs_le.mp (quadraticReal_bound x hx _ η hP)).2
  have hq := (abs_le.mp (quadraticReal_bound x hx _ η hQ)).2
  have hr := (abs_le.mp (quadraticReal_bound x hx _ η hR)).2
  simp only [quadraticReal_sub, quadraticReal_smul] at hp hq hr ⊢
  linarith

end PolyCounterexample.Spectral
