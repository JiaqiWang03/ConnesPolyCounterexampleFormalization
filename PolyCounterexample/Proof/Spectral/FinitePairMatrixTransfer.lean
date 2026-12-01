module

public import PolyCounterexample.Proof.Spectral.SymmetricConjugation
public import PolyCounterexample.Proof.Spectral.FinitePairCoefficientTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open Certificate FinitePair FiniteRegular ThomGame.Analysis
open scoped BigOperators

variable {d : ℕ} [NeZero d]
local instance : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _

/-- Equation (3.8), with the actual normal-word action. The stronger bound
278528 ε was obtained by collecting the three blocks separately. -/
theorem finitePair_action_error {r : ℕ} (V : Input r (UnitaryMatrix d))
    (ε : ℝ) (hε : 0 ≤ ε) (hV : V.Defects (matrixInvariantLength d) (17 * ε))
    (hr : r ≤ 3) (g h : GroupData r) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    ‖(symmetricConjugation V g * symmetricConjugation V h - symmetricConjugation V (g * h))
      (finiteMatrixHilbertEquiv d X)‖ ≤ (2 : ℝ)^52 * ε := by
  have he := symmetricConjugation_product_error V (17 * ε) (by positivity) hV hr g h X hX
  refine he.trans ?_
  norm_num
  linarith

/-- Transfer the finite pair polynomial lower bound to its approximate
matrix action, including the normal-word multiplication error. -/
theorem finitePair_matrix_quadratic {r : ℕ} (V : Input r (UnitaryMatrix d))
    (ε : ℝ) (hε : 0 ≤ ε) (hV : V.Defects (matrixInvariantLength d) (17 * ε))
    (hr : r ≤ 3) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    -((16 : ℝ) + 3 * 5^7) * ((2 : ℝ)^52 * ε) ≤
      (inner ℂ (finiteMatrixHilbertEquiv d X)
        ((transferredPairLaplacian (symmetricConjugation V) *
          transferredPairLaplacian (symmetricConjugation V) -
          (17 / 32 : ℝ) • transferredPairLaplacian (symmetricConjugation V))
            (finiteMatrixHilbertEquiv d X))).re := by
  have hx : ‖finiteMatrixHilbertEquiv d X‖ ≤ 1 := by
    rw [finiteMatrixHilbert_norm]
    exact (hsNorm_le_matrixOpNorm X).trans hX
  have he := pair_quadratic_transfer (symmetricConjugation V) (symmetricConjugation_one V)
    (symmetricConjugation_star V) (finiteMatrixHilbertEquiv d X) hx ((2 : ℝ)^52 * ε)
    (by positivity) (fun g h => finitePair_action_error V ε hε hV hr g h X hX)
  have hcard : (5 * (5^r * 5^r) : ℕ) ≤ 5^7 := by
    have hp : (5 : ℕ)^r ≤ 5^3 := Nat.pow_le_pow_right (by decide) hr
    calc
      _ ≤ 5 * (5^3 * 5^3) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hp hp)
      _ = _ := by norm_num
  have hcard' : ((5 * (5^r * 5^r) : ℕ) : ℝ) ≤ 5^7 := by exact_mod_cast hcard
  refine le_trans ?_ he
  have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ (2 : ℝ)^52 * ε)
  linarith

theorem finitePair_matrix_idempotence {r : ℕ} (V : Input r (UnitaryMatrix d))
    (ε : ℝ) (hε : 0 ≤ ε) (hV : V.Defects (matrixInvariantLength d) (17 * ε))
    (hr : r ≤ 3) (K : Subgroup (GroupData r)) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    ‖(subgroupLinearAverage (symmetricConjugation V) K *
        subgroupLinearAverage (symmetricConjugation V) K -
        subgroupLinearAverage (symmetricConjugation V) K) (finiteMatrixHilbertEquiv d X)‖ ≤
      (2 : ℝ)^52 * ε :=
  subgroup_idempotence_transfer (symmetricConjugation V) K (finiteMatrixHilbertEquiv d X)
    ((2 : ℝ)^52 * ε) (fun g h => finitePair_action_error V ε hε hV hr g h X hX)

theorem finite_vector_pair_matrix_quadratic (U : FiniteRelations.Generator → UnitaryMatrix d)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : FiniteRelations.Defects U ε) (useX : Bool)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    -((16 : ℝ) + 3 * 5^7) * ((2 : ℝ)^52 * ε) ≤
      (inner ℂ (finiteMatrixHilbertEquiv d X)
        ((transferredPairLaplacian (symmetricConjugation (FiniteRelations.vectorPairInput U useX)) *
          transferredPairLaplacian (symmetricConjugation (FiniteRelations.vectorPairInput U useX)) -
          (17 / 32 : ℝ) • transferredPairLaplacian
            (symmetricConjugation (FiniteRelations.vectorPairInput U useX)))
              (finiteMatrixHilbertEquiv d X))).re :=
  finitePair_matrix_quadratic _ ε hε (FiniteRelations.vectorPairInput_defects U ε hU hε useX)
    (by decide) X hX

theorem finite_scalar_pair_matrix_quadratic (U : FiniteRelations.Generator → UnitaryMatrix d)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : FiniteRelations.Defects U ε)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    -((16 : ℝ) + 3 * 5^7) * ((2 : ℝ)^52 * ε) ≤
      (inner ℂ (finiteMatrixHilbertEquiv d X)
        ((transferredPairLaplacian (symmetricConjugation (FiniteRelations.scalarPairInput U)) *
          transferredPairLaplacian (symmetricConjugation (FiniteRelations.scalarPairInput U)) -
          (17 / 32 : ℝ) • transferredPairLaplacian
            (symmetricConjugation (FiniteRelations.scalarPairInput U)))
              (finiteMatrixHilbertEquiv d X))).re :=
  finitePair_matrix_quadratic _ ε hε (FiniteRelations.scalarPairInput_defects U ε hU hε)
    (by decide) X hX

end PolyCounterexample.Spectral
