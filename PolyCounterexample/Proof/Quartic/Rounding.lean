module

public import PolyCounterexample.Proof.Quartic.DictionaryRounding
public import PolyCounterexample.Proof.Quartic.SelectorRounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]
variable (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
variable (U : Symbol → UnitaryMatrix d)
variable (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs))
variable (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val)^2 ≤ 5*Real.sqrt (quarticRho xs))

include hxs h2 h4 in
theorem rounded_residual_bound (LR : ShortWord × ShortWord) (hLR : LR ∈ quadraticEquations) :
    hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
      dictionaryShort (fun u => (U u).val) LR.2) ≤ 31*Real.sqrt (quarticRho xs) := by
  have hL := dictionaryShort_error xs hxs (fun u => (U u).val) (by positivity)
    (fun u => matrixOpNorm_unitary_le (U u)) h2 h4 LR.1
  have hR := dictionaryShort_error xs hxs (fun u => (U u).val) (by positivity)
    (fun u => matrixOpNorm_unitary_le (U u)) h2 h4 LR.2
  have hr := rawResidual_bound xs hxs LR hLR
  have he : dictionaryShort (fun u => (U u).val) LR.1-dictionaryShort (fun u => (U u).val) LR.2 =
      (dictionaryShort (fun u => (U u).val) LR.1-matrixShort xs LR.1)+
      (matrixShort xs LR.1-matrixShort xs LR.2)+
      (matrixShort xs LR.2-dictionaryShort (fun u => (U u).val) LR.2) := by abel
  rw [he]
  have hb := hsNorm_add_le (dictionaryShort (fun u => (U u).val) LR.1-matrixShort xs LR.1)
    (matrixShort xs LR.1-matrixShort xs LR.2)
  rw [hsNorm_sub_comm (dictionaryShort (fun u => (U u).val) LR.1) (matrixShort xs LR.1)] at hb
  exact (hsNorm_add_le _ _).trans (by linarith)

include hxs h2 h4 in
theorem rounded_selector_bound :
    hsNorm (unitarySelector (U D.z).val (U D.sz).val) ≤ 121*Real.sqrt (quarticRho xs) := by
  have hr := raw_original_selector_bound xs hxs
  have hp := selector_rounding_error (evalGaussian xs (dictionary D.z))
    (evalGaussian xs (dictionary D.sz)) (U D.z).val (U D.sz).val
    (matrixOpNorm_unitary_le _) (h2 D.z) (h2 D.sz) (h4 D.z)
  rw [hsNorm_sub_comm] at hp
  have he : unitarySelector (U D.z).val (U D.sz).val =
      (unitarySelector (U D.z).val (U D.sz).val-
        unitarySelector (evalGaussian xs (dictionary D.z)) (evalGaussian xs (dictionary D.sz)))+
      unitarySelector (evalGaussian xs (dictionary D.z)) (evalGaussian xs (dictionary D.sz)) := by abel
  rw [he]
  exact (hsNorm_add_le _ _).trans (by linarith)

/-- Package the raw and independently rounded quartic error bounds. -/
theorem quartic_rounding : QuarticRounding := by
  intro d hd xs hxs
  obtain ⟨U,hsign,hself,h2,h4⟩ := exists_dictionary_rounding xs hxs
  refine ⟨quarticRho_nonnegative xs hxs,rawResidual_bound xs hxs,rawSelector_bound xs hxs,
    dictionary_gram_bound xs hxs,U,hsign,hself,h2,fun u => fourth_root_error (h4 u),?_,?_⟩
  · intro LR hLR
    have h := rounded_residual_bound xs hxs U h2 h4 LR hLR
    nlinarith [Real.sqrt_nonneg (quarticRho xs)]
  · have h := rounded_selector_bound xs hxs U h2 h4
    nlinarith [Real.sqrt_nonneg (quarticRho xs)]

end PolyCounterexample.Quartic
