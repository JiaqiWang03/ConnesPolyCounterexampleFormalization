module

public import PolyCounterexample.Proof.Spectral.FinitePairMatrixTransfer
public import PolyCounterexample.Proof.Spectral.FinitePairAverages
public import PolyCounterexample.Proof.Spectral.ThreeAverageIdentity
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

namespace PolyCounterexample.Spectral

open FinitePair FinitePair.GroupData FiniteRegular ThomGame.Analysis

variable {d : ℕ} [NeZero d]

/-- Combine the three finite pair inequalities and idempotence errors into
the quadratic lower bound for the three-average Laplacian. -/
theorem finite_three_average_estimate (U : FiniteRelations.Generator → UnitaryMatrix d)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : FiniteRelations.Defects U ε)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    -((2 : ℝ)^80 * ε) ≤ quadraticReal (finiteMatrixHilbertEquiv d X)
      (threeAverageLaplacian (finiteXAverage U) (finiteYAverage U) (finiteZAverage U) *
        threeAverageLaplacian (finiteXAverage U) (finiteYAverage U) (finiteZAverage U) -
        (1 / 96 : ℝ) • threeAverageLaplacian (finiteXAverage U) (finiteYAverage U) (finiteZAverage U)) := by
  let ξ := finiteMatrixHilbertEquiv d X
  let η := (2 : ℝ)^52 * ε
  let B := ((16 : ℝ) + 3 * 5^7) * η
  have hPQ : -B ≤ quadraticReal ξ (pairResidual (finiteXAverage U) (finiteYAverage U)) := by
    have he := finite_scalar_pair_matrix_quadratic U ε hε hU X hX
    simpa only [B, η, ξ, quadraticReal, pairResidual, neg_mul, transferredPairLaplacian, scalarPair_first_average, scalarPair_second_average]
      using he
  have hPR : -B ≤ quadraticReal ξ (pairResidual (finiteXAverage U) (finiteZAverage U)) := by
    have he := finite_vector_pair_matrix_quadratic U ε hε hU true X hX
    simpa only [B, η, ξ, quadraticReal, pairResidual, neg_mul, transferredPairLaplacian, vectorPair_first_average, vectorPair_second_average,
      ↓reduceIte] using he
  have hQR : -B ≤ quadraticReal ξ (pairResidual (finiteYAverage U) (finiteZAverage U)) := by
    have he := finite_vector_pair_matrix_quadratic U ε hε hU false X hX
    simpa only [B, η, ξ, quadraticReal, pairResidual, neg_mul, transferredPairLaplacian, vectorPair_first_average, vectorPair_second_average,
      ↓reduceIte, Bool.false_eq_true] using he
  have hP : ‖(finiteXAverage U * finiteXAverage U - finiteXAverage U) ξ‖ ≤ η := by
    have he := finitePair_matrix_idempotence (FiniteRelations.scalarPairInput U) ε hε
      (FiniteRelations.scalarPairInput_defects U ε hU hε) (by decide) (scalarSubgroup 1) X hX
    simpa only [scalarPair_first_average] using he
  have hQ : ‖(finiteYAverage U * finiteYAverage U - finiteYAverage U) ξ‖ ≤ η := by
    have he := finitePair_matrix_idempotence (FiniteRelations.scalarPairInput U) ε hε
      (FiniteRelations.scalarPairInput_defects U ε hU hε) (by decide) (vectorSubgroup 1) X hX
    simpa only [scalarPair_second_average] using he
  have hR : ‖(finiteZAverage U * finiteZAverage U - finiteZAverage U) ξ‖ ≤ η := by
    dsimp only [ξ, η]
    have he := finitePair_matrix_idempotence (FiniteRelations.vectorPairInput U true) ε hε
      (FiniteRelations.vectorPairInput_defects U ε hU hε true) (by decide) (vectorSubgroup 3) X hX
    simp only [vectorPair_second_average U true] at he
    exact he
  have hx : ‖ξ‖ ≤ 1 := by
    rw [finiteMatrixHilbert_norm]
    exact (hsNorm_le_matrixOpNorm X).trans hX
  have he := three_average_spectral _ _ _ ξ hx B η hPQ hPR hQR hP hQ hR
  refine le_trans ?_ he
  dsimp only [B, η]
  norm_num
  linarith

end PolyCounterexample.Spectral
