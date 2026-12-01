module

public import PolyCounterexample.Proof.Quartic.DictionaryRounding
public import PolyCounterexample.Proof.Quartic.ProductRounding
public import PolyCounterexample.Proof.Quartic.FourFactorPerturbation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

/-- The four-factor signal evaluated in a matrix dictionary. -/
def quarticSignalValue (ys : Symbol → CMatrix d) : CMatrix d :=
  star (ys D.z2)*ys D.W*ys D.z2*ys D.W

/-- The four dictionary letters occurring in the quartic signal. -/
def quarticSignalLetters : Fin 4 → Letter := ![dagger D.z2,plain D.W,plain D.z2,plain D.W]

theorem eval_quarticSignal (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    evalGaussian xs quarticSignal = quarticSignalValue (fun u => evalGaussian xs (dictionary u)) := by
  simp only [quarticSignal,map_mul,evalGaussian_star xs hxs,quarticSignalValue]

/-- Bound the trace error of the four-factor signal after independent dictionary rounding. -/
theorem quartic_signal_rounding (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (U : Symbol → UnitaryMatrix d)
    (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs))
    (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val)^2 ≤ 5*Real.sqrt (quarticRho xs)) :
    ‖τ (evalGaussian xs quarticSignal-quarticSignalValue (fun u => (U u).val))‖ ≤
      20*Real.sqrt (quarticRho xs)+275*quarticRho xs := by
  let B : Fin 4 → CMatrix d := fun i => matrixLetter xs (quarticSignalLetters i)
  let V : Fin 4 → CMatrix d := fun i => dictionaryLetter (fun u => (U u).val) (quarticSignalLetters i)
  let E : Fin 4 → CMatrix d := fun i => B i-V i
  have he2 (i : Fin 4) : hsNorm (E i) ≤ 5*Real.sqrt (quarticRho xs) :=
    (dictionaryLetter_error xs hxs (fun u => (U u).val) h2 h4 _).1
  have he4 (i : Fin 4) : schattenFour (E i) ≤ Real.sqrt (5*Real.sqrt (quarticRho xs)) :=
    Real.le_sqrt_of_sq_le (dictionaryLetter_error xs hxs (fun u => (U u).val) h2 h4 _).2
  have hn (i : Fin 4) : matrixOpNorm (V i) ≤ 1 := by
    dsimp only [V,dictionaryLetter]
    split <;> simpa only [matrixOpNorm_star] using matrixOpNorm_unitary_le (U (quarticSignalLetters i).1)
  have hb := four_factor_perturbation B V E (by positivity) (by positivity)
    (fun i => by dsimp only [E]; abel) hn he2 he4
  have hβ : Real.sqrt (5*Real.sqrt (quarticRho xs))^2 = 5*Real.sqrt (quarticRho xs) :=
    Real.sq_sqrt (by positivity)
  have hρ := Real.sq_sqrt (quarticRho_nonnegative xs hxs)
  rw [show Real.sqrt (5*Real.sqrt (quarticRho xs))^4 =
      (Real.sqrt (5*Real.sqrt (quarticRho xs))^2)^2 by ring,hβ] at hb
  rw [eval_quarticSignal xs hxs]
  have he : B 0*B 1*B 2*B 3-V 0*V 1*V 2*V 3 =
      quarticSignalValue (fun u => evalGaussian xs (dictionary u))-quarticSignalValue (fun u => (U u).val) := by
    change evalGaussian xs (star (dictionary D.z2))*evalGaussian xs (dictionary D.W)*
      evalGaussian xs (dictionary D.z2)*evalGaussian xs (dictionary D.W)-
        quarticSignalValue (fun u => (U u).val) = _
    rw [evalGaussian_star xs hxs]
    rfl
  rw [he] at hb
  nlinarith

theorem quartic_signal_unitary_bound (U : Symbol → UnitaryMatrix d) :
    ‖τ (quarticSignalValue (fun u => (U u).val))‖ ≤ 1 := by
  let V := (U D.z2)⁻¹*U D.W*U D.z2*U D.W
  have he : quarticSignalValue (fun u => (U u).val) = V.val := by
    simp only [quarticSignalValue,V,Matrix.UnitaryGroup.mul_val,Matrix.UnitaryGroup.inv_val]
  rw [he]
  exact (norm_normalizedTrace_le_matrixOpNorm _).trans (matrixOpNorm_unitary_le V)

theorem quartic_trace_identity (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    (τ (evalGaussian xs fFlat)).re =
      -1+2*(τ (evalGaussian xs quarticSignal)).re+(omegaFlat : ℝ)*quarticRho xs := by
  simp only [fFlat,flatPolynomial,map_add,map_neg,map_one,map_zsmul,evalGaussian_star xs hxs,
    ThomGame.Analysis.normalizedTrace_add,ThomGame.Analysis.normalizedTrace_star,Complex.add_re,Complex.star_def,Complex.conj_re,
    trace_zsmul_real]
  have hc : (omegaFlat : ℝ) = 14*(quarticScale : ℝ) := by rw [omegaFlat_eq_scale]; push_cast; rfl
  have hn : (τ (-1 : CMatrix d)).re = -1 := by
    have he : (-1 : CMatrix d) = (-1 : ℂ) • (1 : CMatrix d) := by simp
    rw [he,ThomGame.Analysis.normalizedTrace_smul,ThomGame.Analysis.normalizedTrace_one]
    norm_num
  rw [hn,hc,quarticRho]
  ring

/-- The global estimate used for the large-penalty branch of A.6. No input
operator-norm restriction is present. -/
theorem quartic_trace_lower (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    -3-64*Real.sqrt (quarticRho xs)-1024*quarticRho xs+(omegaFlat : ℝ)*quarticRho xs ≤
      (τ (evalGaussian xs fFlat)).re := by
  obtain ⟨U,_hsign,_hself,h2,h4⟩ := exists_dictionary_rounding xs hxs
  have hp := quartic_signal_rounding xs hxs U h2 h4
  have hu := quartic_signal_unitary_bound U
  have hr := Complex.abs_re_le_norm (τ (evalGaussian xs quarticSignal-quarticSignalValue (fun u => (U u).val)))
  have hb := Complex.abs_re_le_norm (τ (quarticSignalValue (fun u => (U u).val)))
  rw [ThomGame.Analysis.normalizedTrace_sub,Complex.sub_re] at hr
  rw [ThomGame.Analysis.normalizedTrace_sub] at hp
  rw [quartic_trace_identity xs hxs]
  have h1 := (abs_le.mp (hr.trans hp)).1
  have h2 := (abs_le.mp (hb.trans hu)).1
  nlinarith [quarticRho_nonnegative xs hxs,Real.sqrt_nonneg (quarticRho xs)]

end PolyCounterexample.Quartic
