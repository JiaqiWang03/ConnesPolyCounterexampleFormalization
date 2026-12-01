module

public import PolyCounterexample.Proof.Quartic.MatrixSelector
public import PolyCounterexample.Proof.Quartic.Rounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

theorem fifth_selector_small_bound (g : UnitaryMatrix d) (s : CMatrix d)
    (hs : star s = s) (hss : s^2 = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hH : hsNorm (unitarySelector g.val s) ≤ 128*Real.sqrt ρ) :
    hsNorm (g.val^5-1) ≤ 256*Real.sqrt (Real.sqrt ρ) := by
  have h := matrix_selector_estimate g s hs hss
  have hsq := Real.sq_sqrt hρ
  have hsqrt := Real.sqrt_nonneg ρ
  have hsqrt1 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1
  have hρs : ρ ≤ Real.sqrt ρ := by nlinarith
  have hHsq := (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mpr hH
  have hb : hsNorm (g.val^5-1)^2 ≤ 16704*Real.sqrt ρ := by
    nlinarith
  have hfour := Real.sq_sqrt (Real.sqrt_nonneg ρ)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  nlinarith

/-- Transfer the selector estimate to a fourth-root bound for the rounded fifth-power defect. -/
theorem rounded_fifth_bound (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (U : Symbol → UnitaryMatrix d)
    (hself : ∀ u, 15 ≤ u.val → star (U u).val = (U u).val)
    (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs))
    (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val)^2 ≤ 5*Real.sqrt (quarticRho xs))
    (hρ1 : quarticRho xs ≤ 1) :
    hsNorm ((U D.z).val^5-1) ≤ 256*Real.sqrt (Real.sqrt (quarticRho xs)) := by
  have hs := hself D.sz (by decide)
  have hss : (U D.sz).val^2 = 1 := by
    have h := (U D.sz).prop.1
    change star (U D.sz).val*(U D.sz).val = 1 at h
    simpa only [hs,pow_two] using h
  apply fifth_selector_small_bound (U D.z) (U D.sz).val hs hss
    (quarticRho_nonnegative xs hxs) hρ1
  have h := rounded_selector_bound xs hxs U h2 h4
  nlinarith [Real.sqrt_nonneg (quarticRho xs)]

end PolyCounterexample.Quartic
