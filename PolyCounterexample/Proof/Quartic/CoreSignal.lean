module

public import PolyCounterexample.Proof.Quartic.CoreRetained
public import PolyCounterexample.Proof.Quartic.SmallPenaltyBudgets
public import PolyCounterexample.Proof.Rigidity.SignalTrace
public import PolyCounterexample.Proof.Rigidity.Reflection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

/-- Bound the trace displacement between the rounded and corrected core signals. -/
theorem core_signal_displacement (U : Symbol → UnitaryMatrix d) (t z s : UnitaryMatrix d)
    {e : ℝ} (hc : CoreComparison U t z s e) :
    ‖τ (quarticSignalValue (fun u => (U u).val)-
      ((UnitaryReadout.z2 t z)⁻¹*(U D.a*t^3*(U D.a)⁻¹)*
        UnitaryReadout.z2 t z*(U D.a*t^3*(U D.a)⁻¹)).val)‖ ≤ 168*e := by
  let H := UnitaryReadout.z2 t z
  let W := U D.a*t^3*(U D.a)⁻¹
  have h1 := unitaryDist_mul_three (U D.z2)⁻¹ (U D.W) (U D.z2) H⁻¹ W H
  rw [unitaryDist_inverse] at h1
  have h2 := unitaryDist_mul_pair ((U D.z2)⁻¹*U D.W*U D.z2) (U D.W) (H⁻¹*W*H) W
  have hnorm := norm_normalizedTrace_le_hsNorm
    (((U D.z2)⁻¹*U D.W*U D.z2*U D.W).val-(H⁻¹*W*H*W).val)
  change ‖τ (((U D.z2)⁻¹*U D.W*U D.z2*U D.W).val-(H⁻¹*W*H*W).val)‖ ≤ _
  change ‖τ (((U D.z2)⁻¹*U D.W*U D.z2*U D.W).val-(H⁻¹*W*H*W).val)‖ ≤
    unitaryDist ((U D.z2)⁻¹*U D.W*U D.z2*U D.W) (H⁻¹*W*H*W) at hnorm
  have hz2 : unitaryDist (U D.z2) H ≤ 48*e := hc.z2
  have hW : unitaryDist (U D.W) W ≤ 36*e := hc.W
  linarith

/-- Reflection is applied at a fixed positive tolerance below δ; this also
covers vanishing penalty, without requiring a positive observed defect. -/
theorem corrected_quartic_signal_lower (a t z q s : UnitaryMatrix d)
    (hq : q*q = 1) (ht6 : t^6 = 1) (htq : q*t*q = t⁻¹) (hzq : q*z*q = z⁻¹)
    (hss : s*s = 1) (hs3 : (q*s)^3 = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : (omegaFlat:ℝ)*ρ < 4)
    (hpen : ∀ i : Fin 15, unitaryLength (UnitaryReadout.retained s a t z q i) ≤
      (2:ℝ)^15*Real.sqrt (Real.sqrt ρ)) :
    1-(5*NormalizationParameters.output)^2 ≤
      -1+2*(τ ((UnitaryReadout.z2 t z)⁻¹*(a*t^3*a⁻¹)*
        UnitaryReadout.z2 t z*(a*t^3*a⁻¹)).val).re := by
  let V := UnitaryReadout.full (s*z*s) a t z q
  let H := UnitaryReadout.z2 t z
  let W := a*t^3*a⁻¹
  have hδ := Rounding.relation_tolerance_pos_le_one.1
  have hfull := (Rigidity.retained_full_recovery98 d s a t z q
    ((2:ℝ)^15*Real.sqrt (Real.sqrt ρ)) hss hq htq hzq ht6 hs3 (by positivity) hpen).1
  have hbudget := small_quartic_fourth_root hρ hsmall
  have hclosed : FullRelations.Defects98 V (3*RigidityParameters.relationTolerance/4) := by
    intro R hR
    have h := hfull R hR
    have hb : 3*(2:ℝ)^13*((2:ℝ)^15*Real.sqrt (Real.sqrt ρ)) ≤
        (2:ℝ)^30*Real.sqrt (Real.sqrt ρ) := by
      nlinarith [Real.sqrt_nonneg (Real.sqrt ρ)]
    exact h.trans (hb.trans (hbudget.le.trans (by linarith)))
  have hv : t^3*t^3 = 1 := by
    rw [← pow_add]
    exact ht6
  have hr := Rigidity.reflection_estimate98 d V (3*RigidityParameters.relationTolerance/4)
    (by positivity) (by linarith) hclosed
  change hsNorm (H.val*W.val-W.val*H.val) ≤ 5*NormalizationParameters.output at hr
  have hW : W*W = 1 := by
    change (a*t^3*a⁻¹)*(a*t^3*a⁻¹) = 1
    calc
      _ = a*(t^3*t^3)*a⁻¹ := by group
      _ = 1 := by rw [hv,mul_one,mul_inv_cancel]
  change 1-(5*NormalizationParameters.output)^2 ≤ -1+2*(τ (H⁻¹*W*H*W).val).re
  rw [Rounding.unitary_signal_trace H W hW]
  have hn := hsNorm_nonneg (H.val*W.val-W.val*H.val)
  nlinarith

end PolyCounterexample.Quartic
