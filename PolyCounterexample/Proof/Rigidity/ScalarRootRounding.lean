module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

/-- The unit complex number at a real phase. -/
def circlePhase (t : ℝ) : ℂ := Complex.exp (Complex.I*(t:ℂ))

/-- Every circle phase has norm one. -/
theorem circlePhase_norm (t : ℝ) : ‖circlePhase t‖ = 1 := by
  simp [circlePhase, Complex.norm_exp]

/-- Addition of phases corresponds to multiplication on the unit circle. -/
theorem circlePhase_add (s t : ℝ) : circlePhase (s+t) = circlePhase s*circlePhase t := by
  simp only [circlePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Natural multiplication of a phase corresponds to exponentiation. -/
theorem circlePhase_nat_mul (n : ℕ) (t : ℝ) : circlePhase (n*t) = circlePhase t^n := by
  unfold circlePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Integer multiples of `2 * π` give the trivial circle phase. -/
theorem circlePhase_int_period (k : ℤ) : circlePhase (2*Real.pi*k) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  unfold circlePhase
  congr 1
  push_cast
  ring

/-- Distance between phases is distance of their difference from one. -/
theorem circlePhase_difference (s t : ℝ) :
    ‖circlePhase s-circlePhase t‖ = ‖circlePhase (s-t)-1‖ := by
  have he : circlePhase s-circlePhase t = circlePhase t*(circlePhase (s-t)-1) := by
    rw [mul_sub, ← circlePhase_add, mul_one]
    congr 2
    ring
  rw [he, norm_mul, circlePhase_norm, one_mul]

/-- Within the principal phase range, powering does not decrease distance from one. -/
theorem circlePhase_power_distance (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : (n:ℝ)*|t| ≤ Real.pi) :
    ‖circlePhase t-1‖ ≤ ‖circlePhase ((n:ℝ)*t)-1‖ := by
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have htn : |t| ≤ Real.pi := by nlinarith [abs_nonneg t]
  have ha : |t/2| ≤ Real.pi := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [Real.pi_pos]
  have hb : |(n:ℝ)*t/2| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.pi_pos]
  simp only [circlePhase, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi ha, Real.abs_sin_eq_sin_abs_of_abs_le_pi hb]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have h := abs_nonneg (t/2)
    linarith [Real.pi_pos]
  · rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · simp only [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have he : |t| ≤ (n:ℝ)*|t| := by nlinarith [abs_nonneg t]
    exact div_le_div_of_nonneg_right he (abs_nonneg _)

/-- A nearest root of unity has error bounded by the nth-power residual. -/
theorem exists_circle_root_approx (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w^n = 1 ∧ ‖w‖ = 1 ∧ ‖z-w‖ ≤ ‖z^n-1‖ := by
  let θ := z.arg
  let u := (n:ℝ)*θ/(2*Real.pi)
  let k := round u
  let a := 2*Real.pi*(k:ℝ)/(n:ℝ)
  have hnpos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hnpos
  have hπ : 0 < 2*Real.pi := by positivity
  have hπ0 : 2*Real.pi ≠ 0 := ne_of_gt hπ
  have ha : (n:ℝ)*a = 2*Real.pi*(k:ℝ) := by dsimp [a]; field_simp
  have hd : (n:ℝ)*(θ-a) = 2*Real.pi*(u-(k:ℝ)) := by
    dsimp [a,u]
    field_simp <;> ring
  have herr : (n:ℝ)*|θ-a| ≤ Real.pi := by
    have he := congrArg abs hd
    rw [abs_mul, abs_of_pos hnpos, abs_mul, abs_of_pos hπ] at he
    have hb := abs_sub_round u
    change |u-(k:ℝ)| ≤ 1/2 at hb
    nlinarith
  have hroot : circlePhase a^n = 1 := by
    rw [← circlePhase_nat_mul, ha, circlePhase_int_period]
  have hzphase : circlePhase θ = z := by
    have he := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at he
    simpa only [circlePhase, θ, mul_comm] using he
  have hfactor : z = circlePhase a*circlePhase (θ-a) := by
    rw [← circlePhase_add]
    convert hzphase.symm using 2 <;> ring
  have hpower : circlePhase ((n:ℝ)*(θ-a)) = z^n := by
    rw [circlePhase_nat_mul, hfactor, mul_pow, hroot, one_mul]
  refine ⟨circlePhase a, hroot, circlePhase_norm a, ?_⟩
  calc
    ‖z-circlePhase a‖ = ‖circlePhase (θ-a)-1‖ := by rw [← hzphase, circlePhase_difference]
    _ ≤ ‖circlePhase ((n:ℝ)*(θ-a))-1‖ := circlePhase_power_distance n hn (θ-a) herr
    _ = ‖z^n-1‖ := by rw [hpower]

end PolyCounterexample.Rounding
