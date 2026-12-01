module

public import PolyCounterexample.Proof.Rigidity.SignalTrace
public import PolyCounterexample.Proof.Rigidity.SmallPenaltyBudgets
public import PolyCounterexample.Proof.Rigidity.Reflection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- A supplied 98-relation reflection estimate bounds the corrected literal signal. -/
theorem corrected_signal_lower_of_reflection_estimate98 (hReflection : ReflectionEstimate98)
    {d : ℕ} [NeZero d] (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (h6 : (S 3*S 5)^6 = 1) (h3 : (S 5*S 0)^3 = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (M:ℝ)*ρ < 4)
    (hpen : ∀ k : Fin 15, unitaryLength (FreeMonoid.lift S (retainedPenalty k)) ≤ 793*Real.sqrt ρ) :
    1-(5*NormalizationParameters.output)^2 ≤ -1+2*(τ (FreeMonoid.lift S omega).val).re := by
  let a := S 1*S 2
  let t := S 3*S 5
  let z := S 4*S 5
  let q := S 5
  let U := UnitaryReadout.full (S 0*z*S 0) a t z q
  let H := t^2*z*(t^2)⁻¹
  let W := a*t^3*a⁻¹
  have hδ := relation_tolerance_pos_le_one.1
  have hbudget := (small_penalty_budgets hρ hsmall).1
  have hfull := Rigidity.full_defects98_of_literal_penalties S hS h6 h3
    (show 0 ≤ 793*Real.sqrt ρ by positivity) hpen
  change FullRelations.Defects98 U (3*(2:ℝ)^13*(793*Real.sqrt ρ)) at hfull
  have hclosed : FullRelations.Defects98 U (3*RigidityParameters.relationTolerance/4) := by
    intro R hR
    exact (hfull R hR).trans (hbudget.le.trans (by linarith))
  have hv : t^3*t^3 = 1 := by
    rw [← pow_add]
    exact h6
  have hr := hReflection d U (3*RigidityParameters.relationTolerance/4)
    (by positivity) (by linarith) hclosed
  dsimp only at hr
  change hsNorm (H.val*W.val-W.val*H.val) ≤ 5*NormalizationParameters.output at hr
  have hW : W*W = 1 := by
    change (a*t^3*a⁻¹)*(a*t^3*a⁻¹) = 1
    calc
      _ = a*(t^3*t^3)*a⁻¹ := by group
      _ = 1 := by rw [hv, mul_one, mul_inv_cancel]
  have hid : FreeMonoid.lift S omega = H⁻¹*W*H*W := literal_signal_dictionary S hS
  rw [hid, unitary_signal_trace H W hW]
  have hn := hsNorm_nonneg (H.val*W.val-W.val*H.val)
  nlinarith

/-- Reflection bounds the literal signal after correcting the two finite orders. -/
theorem corrected_signal_lower {d : ℕ} [NeZero d] (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (h6 : (S 3*S 5)^6 = 1) (h3 : (S 5*S 0)^3 = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (M:ℝ)*ρ < 4)
    (hpen : ∀ k : Fin 15, unitaryLength (FreeMonoid.lift S (retainedPenalty k)) ≤ 793*Real.sqrt ρ) :
    1-(5*NormalizationParameters.output)^2 ≤ -1+2*(τ (FreeMonoid.lift S omega).val).re :=
  corrected_signal_lower_of_reflection_estimate98 Rigidity.reflection_estimate98
    S hS h6 h3 hρ hsmall hpen

/-- A supplied 98-relation reflection estimate gives the small-penalty signal lower bound. -/
theorem small_penalty_signal_lower_of_reflection_estimate98 (hReflection : ReflectionEstimate98)
    {d : ℕ} [NeZero d] (A : Fin 6 → CMatrix d)
    (hA : ∀ j, Matrix.IsHermitian (A j)) (hAnorm : ∀ j, matrixOpNorm (A j) ≤ 1)
    (hsmall : (M:ℝ)*roundingPenalty A (fun i => retainedPenalty i) < 4) :
    (3/4:ℝ) ≤ -1+2*(τ (evalWord A omega)).re := by
  let ρ := roundingPenalty A (fun i => retainedPenalty i)
  have hρ : 0 ≤ ρ := Finset.sum_nonneg (fun k _ => wordPenalty_nonneg (evalWord_contraction A hAnorm _))
  obtain ⟨S,hS,h6,h3,hnear,hpen⟩ := corrected_tuple d A hA hAnorm
  have hs := corrected_signal_lower_of_reflection_estimate98 hReflection
    S hS h6 h3 hρ hsmall hpen
  have hp := signal_perturb_lower A (fun j => (S j).val) hAnorm
    (fun j => matrixOpNorm_unitary_le _) (show 0 ≤ 11*Real.sqrt ρ by positivity) hnear
  rw [evalWord_unitary S omega] at hp
  have hb := (small_penalty_budgets hρ hsmall).2
  change 1-(5*NormalizationParameters.output)^2 ≤ -1+2*(τ (FreeMonoid.lift S omega).val).re at hs
  change -1+2*(τ (FreeMonoid.lift S omega).val).re-72*(11*Real.sqrt ρ) ≤
    -1+2*(τ (evalWord A omega)).re at hp
  linarith

/-- Small literal penalties imply the required lower bound on the uncorrected signal. -/
theorem small_penalty_signal_lower {d : ℕ} [NeZero d] (A : Fin 6 → CMatrix d)
    (hA : ∀ j, Matrix.IsHermitian (A j)) (hAnorm : ∀ j, matrixOpNorm (A j) ≤ 1)
    (hsmall : (M:ℝ)*roundingPenalty A (fun i => retainedPenalty i) < 4) :
    (3/4:ℝ) ≤ -1+2*(τ (evalWord A omega)).re :=
  small_penalty_signal_lower_of_reflection_estimate98 Rigidity.reflection_estimate98
    A hA hAnorm hsmall

end PolyCounterexample.Rounding
