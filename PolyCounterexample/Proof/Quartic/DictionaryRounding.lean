module

public import PolyCounterexample.Proof.Quartic.SignRounding
public import PolyCounterexample.Proof.Quartic.DefectGraph
public import PolyCounterexample.Spec.QuarticRounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis Rounding
variable {d : ℕ} [NeZero d]

theorem dictionary_selfadjoint (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (u : Symbol) (hu : 15 ≤ u.val) : star (evalGaussian xs (dictionary u)) = evalGaussian xs (dictionary u) := by
  fin_cases u <;> norm_num at hu
  all_goals
    change star (evalGaussian xs (T _)) = evalGaussian xs (T _)
    rw [evalGaussian_T]
    exact hxs _

/-- Choose independently at each dictionary coordinate. The selfadjoint
coordinates use the prescribed sign; the complex coordinates use completed
polar factors from `exists_polar_rounding`. -/
theorem exists_dictionary_rounding (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    ∃ U : Symbol → UnitaryMatrix d,
      (∀ u, 15 ≤ u.val → (U u).val = matrixSign (evalGaussian xs (dictionary u))) ∧
      (∀ u, 15 ≤ u.val → star (U u).val = (U u).val) ∧
      (∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs)) ∧
      (∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val)^2 ≤ 5*Real.sqrt (quarticRho xs)) := by
  have hex (u : Symbol) : ∃ U : UnitaryMatrix d,
      (15 ≤ u.val → U.val = matrixSign (evalGaussian xs (dictionary u))) ∧
      hsNorm (evalGaussian xs (dictionary u)-U.val) ≤ gramDefect (evalGaussian xs (dictionary u)) ∧
      schattenFour (evalGaussian xs (dictionary u)-U.val)^2 ≤ gramDefect (evalGaussian xs (dictionary u)) := by
    by_cases hu : 15 ≤ u.val
    · have hA : Matrix.IsHermitian (evalGaussian xs (dictionary u)) := dictionary_selfadjoint xs hxs u hu
      have hs := matrixSign_symmetry hA
      let U : UnitaryMatrix d := ⟨matrixSign (evalGaussian xs (dictionary u)),by
        constructor <;> simpa only [hs.1] using hs.2⟩
      exact ⟨U,fun _ => rfl,matrixSign_gram_bounds hA⟩
    · obtain ⟨U,h2,h4⟩ := exists_polar_rounding (evalGaussian xs (dictionary u))
      exact ⟨U,fun hu' => False.elim (hu hu'),h2,h4⟩
  choose U hs h2 h4 using hex
  refine ⟨U,hs,?_,?_,?_⟩
  · intro u hu
    rw [hs u hu]
    exact (matrixSign_symmetry (show Matrix.IsHermitian (evalGaussian xs (dictionary u)) from
      dictionary_selfadjoint xs hxs u hu)).1
  · intro u
    exact (h2 u).trans (dictionary_gram_bound xs hxs u)
  · intro u
    exact (h4 u).trans (dictionary_gram_bound xs hxs u)

/-- Convert the squared fourth-norm rounding estimate to its unsquared form. -/
theorem fourth_root_error {E : CMatrix d} {ρ : ℝ} (hE : schattenFour E^2 ≤ 5*Real.sqrt ρ) :
    schattenFour E ≤ Real.sqrt 5*Real.sqrt (Real.sqrt ρ) := by
  calc
    _ ≤ Real.sqrt (5*Real.sqrt ρ) := Real.le_sqrt_of_sq_le hE
    _ = _ := Real.sqrt_mul (by norm_num) _

end PolyCounterexample.Quartic
