module

public import PolyCounterexample.Proof.Rigidity.CommutatorWords
public import PolyCounterexample.Proof.Rigidity.ReflectionBudgets
public import PolyCounterexample.Solution.ApproximateCommutants
public import PolyCounterexample.Solution.FiniteSpectral
public import PolyCounterexample.Solution.IntegerSpectral
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxRecDepth 10000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis ThomGame.Word RigidityParameters
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Construct an approximately commutant algebra with the prescribed spectral bounds. -/
theorem exists_algebra (V : Fin m → UnitaryMatrix n) {lam C ε : ℝ}
    (hp : PaperInput m lam C) (hε : 0 ≤ ε) (hsmall : ε ≤ relationTolerance)
    (hspec : MatrixSpectralInput V lam (C * ε)) :
    ∃ A : StarSubalgebra ℂ (CMatrix n),
      (∀ X : CMatrix n, matrixOpNorm X ≤ 1 →
        hsNorm (X - matrixTraceProjection A X) ≤
          (Real.sqrt NormalizationParameters.k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + NormalizationParameters.epsilon) ∧
      (∀ a : CMatrix n, a ∈ A → matrixOpNorm a ≤ 1 → ∀ j,
        commError a (V j) ≤ NormalizationParameters.epsilon) := by
  have hl0 : 0 < lam := paper_lam_pos hp
  have hl1 : lam < 1 := by
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hC : 0 ≤ C := by
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> positivity
  obtain ⟨A, hA, hc⟩ := Checked.approximate_commutants n m V lam C zetaAlg ε
    hl0 hl1 hC zetaAlg_pos zetaAlg_lt_one hε (hsmall.trans (spectral_tolerance_budget _ _ _ hp)) hspec
  refine ⟨A, ?_, ?_⟩
  · intro X hX
    exact (hA X hX).trans (add_le_add
      (mul_le_mul_of_nonneg_right (spectral_coefficient_le hp) (Real.sqrt_nonneg _)) algebra_error_budget.1)
  · intro a ha hna j
    exact (hc a ha hna j).trans (algebra_error_budget.2 _ _ _ hp)

/-- Construct the finite-relation and action algebras used for rigidity. -/
theorem exists_rigidity_algebras (U : FullRelations.Generator → UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ relationTolerance) (h : FullRelations.Defects U ε) :
    ∃ A B : StarSubalgebra ℂ (CMatrix n),
      (∀ X : CMatrix n, matrixOpNorm X ≤ 1 → hsNorm (X - matrixTraceProjection A X) ≤
        (Real.sqrt NormalizationParameters.k)⁻¹ * Real.sqrt (matrixMarkovEnergy (finiteSpectralTuple (FullRelations.finiteTuple U)) X) + NormalizationParameters.epsilon) ∧
      (∀ a : CMatrix n, a ∈ A → matrixOpNorm a ≤ 1 → ∀ g : Fin 5,
        commError a (U (FullRelations.basic g)) ≤ NormalizationParameters.epsilon) ∧
      (∀ X : CMatrix n, matrixOpNorm X ≤ 1 → hsNorm (X - matrixTraceProjection B X) ≤
        (Real.sqrt NormalizationParameters.k)⁻¹ * Real.sqrt (matrixMarkovEnergy (FullRelations.actionTuple U) X) + NormalizationParameters.epsilon) ∧
      (∀ b : CMatrix n, b ∈ B → matrixOpNorm b ≤ 1 → ∀ j,
        commError b (FullRelations.actionTuple U j) ≤ NormalizationParameters.epsilon) := by
  letI : NeZero FiniteRelations.averagingWords.length := ⟨by rw [FiniteRelations.averagingWords_length]; decide⟩
  have hpH : PaperInput FiniteRelations.averagingWords.length (1/96) (2^80) := by
    left; exact ⟨FiniteRelations.averagingWords_length, rfl, rfl⟩
  have hsH : MatrixSpectralInput (finiteSpectralTuple (FullRelations.finiteTuple U)) (1/96) ((2^80) * ε) := by
    intro X hX
    simpa only [matrixMarkovDefect, finiteMarkovDefect, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using
        Checked.finite_spectral_estimate n (FullRelations.finiteTuple U) ε hε h.finite X hX
  obtain ⟨A, hA, hcA⟩ := exists_algebra _ hpH hε hsmall hsH
  have hsK : MatrixSpectralInput (FullRelations.actionTuple U) (1/144) (26 * ε) := by
    intro X hX
    simpa only [matrixMarkovDefect, integerMarkovDefect, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, neg_mul] using
        Checked.integer_spectral_estimate n (FullRelations.actionTuple U) ε hε h.integer X hX
  obtain ⟨B, hB, hcB⟩ := exists_algebra _ (show PaperInput 6 (1/144) 26 from Or.inr ⟨rfl, rfl, rfl⟩) hε hsmall hsK
  refine ⟨A, B, hA, ?_, hB, hcB⟩
  intro a ha hna g
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (FullRelations.basic_mem_averaging g)
  have he := hcA a ha hna j
  simpa only [finiteSpectralTuple, hj, eval_generator, FullRelations.basic_eq_finite,
    FullRelations.finiteTuple, Function.comp_apply] using he

end PolyCounterexample.Rigidity
