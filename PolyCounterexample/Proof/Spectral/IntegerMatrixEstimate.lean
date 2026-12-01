module

public import PolyCounterexample.Proof.Spectral.CertificateEstimate
public import PolyCounterexample.Proof.Spectral.MatrixWordRepresentation
public import ThomGame.Analysis.MatrixLazyMarkov
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open Certificate.IntegerData ThomGame.Analysis ThomGame.Word IntegerRelations
open scoped BigOperators Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d]

theorem matrix_pairing_error (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) (ε : ℝ)
    (hrel : ∀ s, unitaryLength (eval U (relator s)) ≤ ε) (i j : Fin 121) :
    |basisPairing (conjugationTuple U) (finiteMatrixHilbertEquiv d X) (pairIndex i j) -
      rootPairing (conjugationTuple U) (finiteMatrixHilbertEquiv d X)
        (productClasses.get (pairIndex i j).val)| ≤
      2 * (productDepth (pairIndex i j).val : ℝ) * ε := by
  let ξ := finiteMatrixHilbertEquiv d X
  let A := eval U (basis.get i.val)
  let B := eval U (basis.get j.val)
  let R := eval U (roots.get (productClasses.get (pairIndex i j).val))
  have hi : (inner ℂ (basisVector (conjugationTuple U) ξ i)
      (basisVector (conjugationTuple U) ξ j)) = inner ℂ ξ (conjugationHom (A⁻¹ * B) ξ) := by
    simp only [basisVector, ← conjugation_word, map_mul, map_inv]
    exact (conjugationHom A).inner_map_eq_flip ξ (conjugationHom B ξ)
  rw [basisPairing_pairIndex]
  change |(inner ℂ (basisVector (conjugationTuple U) ξ i)
    (basisVector (conjugationTuple U) ξ j)).re -
    (inner ℂ ξ (eval (conjugationTuple U)
      (roots.get (productClasses.get (pairIndex i j).val)) ξ)).re| ≤ _
  rw [hi, ← conjugation_word]
  have he := conjugation_inner_error (A⁻¹ * B) R X hX
  have hd := matrix_basis_product_error_depth U ε hrel i j
  change unitaryDist (A⁻¹ * B) R ≤ (productDepth (pairIndex i j).val : ℝ) * ε at hd
  exact he.trans (by linarith)

/-- Specialize the weighted certificate estimate to matrix conjugation,
using the relator bounds to control every basis pairing. -/
theorem integer_matrix_laplacian_estimate (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hrel : ∀ s, unitaryLength (eval U (relator s)) ≤ ε) :
    -2000 * ε ≤ ‖integerLaplacian (conjugationTuple U) (finiteMatrixHilbertEquiv d X)‖ ^ 2 -
      (1 / 6 : ℝ) * generatorEnergy (conjugationTuple U) (finiteMatrixHilbertEquiv d X) := by
  apply certificate_weighted_spectral_estimate _ _ ε hε
  intro k
  obtain ⟨⟨i, j⟩, hk⟩ := (finProdFinEquiv (m := 121) (n := 121)).surjective k
  have he : pairIndex i j = k := by
    rw [← hk]
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [← he]
  exact matrix_pairing_error U X hX ε hrel i j

end PolyCounterexample.Spectral
