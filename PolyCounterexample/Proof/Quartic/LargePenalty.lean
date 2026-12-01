module

public import PolyCounterexample.Spec.QuarticLargePenalty
public import PolyCounterexample.Proof.Quartic.SignalRounding
public import PolyCounterexample.Proof.Quartic.Collection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace

theorem large_quartic_budget {ω ρ : ℝ} (hω : (2 : ℝ)^24 ≤ ω) (hρ : 0 ≤ ρ) (hlarge : 4 ≤ ω*ρ) :
    (3/4 : ℝ) ≤ -3-64*Real.sqrt ρ-1024*ρ+ω*ρ := by
  have hω0 : 0 ≤ ω := le_trans (by positivity) hω
  have hωρ := mul_le_mul_of_nonneg_right hω hρ
  have h1 : 1024*ρ ≤ ω*ρ/32 := by norm_num at hωρ; linarith
  have h2 : 64*Real.sqrt ρ ≤ ω*ρ/32 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hp : 4*(ω*ρ) ≤ (ω*ρ)^2 := by nlinarith only [hlarge]
    have hs := Real.sq_sqrt hρ
    norm_num at hωρ
    nlinarith only [hp,hs,hωρ,hρ]
  linarith

theorem omegaFlat_large : (2 : ℝ)^24 ≤ (omegaFlat : ℝ) := by
  have hp : (2 : ℝ)^24 ≤ (2 : ℝ)^(4*J+126) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (omegaFlat : ℝ) = 7*(2 : ℝ)^(4*J+126) := by
    simp only [omegaFlat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [he]
  linarith only [hp]

theorem fFour_trace_eq_fFlat {d : ℕ} (xs : Fin 37 → CMatrix d) :
    τ (evalGaussian xs fFour) = τ (evalGaussian xs fFlat) := by
  let tr : CMatrix d →ₗ[ℂ] ℂ :=
    { toFun := τ
      map_add' := ThomGame.Analysis.normalizedTrace_add
      map_smul' := ThomGame.Analysis.normalizedTrace_smul }
  exact (evalGaussian_trace_cyclic xs tr ThomGame.Analysis.normalizedTrace_mul_comm fFour_cyclic).symm

/-- In the large-penalty regime, both flat and collected witnesses have trace at least `3/4`. -/
theorem quartic_large_penalty : QuarticLargePenalty := by
  intro d hd xs hxs hlarge
  have hb := large_quartic_budget omegaFlat_large (quarticRho_nonnegative xs hxs) hlarge
  have h := hb.trans (quartic_trace_lower xs hxs)
  exact ⟨h,by simpa only [fFour_trace_eq_fFlat xs] using h⟩

end PolyCounterexample.Quartic
