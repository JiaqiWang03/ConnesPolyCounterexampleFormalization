module

public import PolyCounterexample.Spec.QuarticMatrixPositive
public import PolyCounterexample.Proof.Quartic.CoreSignal
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- In the small-penalty regime, rounding and reflection give the flat trace lower bound. -/
theorem quartic_small_penalty {d : ℕ} [NeZero d] (xs : Fin 37 → CMatrix d)
    (hxs : ∀ j, star (xs j) = xs j) (hsmall : (omegaFlat:ℝ)*quarticRho xs < 4) :
    (3/4:ℝ) ≤ (τ (evalGaussian xs fFlat)).re := by
  have hρ := quarticRho_nonnegative xs hxs
  have hρ1 : quarticRho xs ≤ 1 := by
    have h := small_quartic_rho hρ hsmall
    exact h.le.trans (by norm_num)
  obtain ⟨U,_hsign,hself,h2,h4⟩ := exists_dictionary_rounding xs hxs
  obtain ⟨t,z,s,ht6,htq,hzq,hss,hs3,hc,hpen⟩ := core_retained_bounds xs hxs U hself h2 h4 hρ1
  have hq := dictionary_symmetry_square U hself D.q (by decide)
  have hsignal := corrected_quartic_signal_lower (U D.a) t z (U D.q) s hq ht6 htq hzq hss hs3 hρ hsmall hpen
  have hround := quartic_signal_rounding xs hxs U h2 h4
  have hcore := core_signal_displacement U t z s hc
  have hroundRe := (Complex.abs_re_le_norm _).trans hround
  have hcoreRe := (Complex.abs_re_le_norm _).trans hcore
  rw [ThomGame.Analysis.normalizedTrace_sub,Complex.sub_re] at hroundRe hcoreRe
  have h1 := (abs_le.mp hroundRe).1
  have h2 := (abs_le.mp hcoreRe).1
  have hb := small_quartic_signal_budget hρ hsmall
  have hω : 0 ≤ (omegaFlat:ℝ)*quarticRho xs :=
    mul_nonneg (le_trans (by positivity) omegaFlat_large) hρ
  rw [quartic_trace_identity xs hxs]
  nlinarith [Real.sqrt_nonneg (quarticRho xs)]

/-- Both quartic witnesses have real trace at least `3/4` in every selfadjoint matrix evaluation. -/
theorem quartic_matrix_positive : QuarticMatrixPositive := by
  intro d hd xs hxs
  refine ⟨fFour_trace_eq_fFlat xs,?_⟩
  by_cases hlarge : 4 ≤ (omegaFlat:ℝ)*quarticRho xs
  · exact quartic_large_penalty d xs hxs hlarge
  · have h := quartic_small_penalty xs hxs (lt_of_not_ge hlarge)
    exact ⟨h,by simpa only [fFour_trace_eq_fFlat xs] using h⟩

end PolyCounterexample.Quartic
