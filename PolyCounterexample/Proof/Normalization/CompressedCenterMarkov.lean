module

public import PolyCounterexample.Proof.Normalization.AbelianAtomSemantics
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d]

theorem traceProjection_self_adjoint (A : StarSubalgebra ℂ (CMatrix d)) (X Y : CMatrix d) :
    normalizedTrace (star (matrixTraceProjection A X) * Y) = normalizedTrace (star X * matrixTraceProjection A Y) := by
  have h := (matrixTraceSubmodule A).inner_starProjection_left_eq_right
    (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d Y)
  simpa only [← matrixTraceProjection_embedding, finiteMatrixHilbert_inner] using h

theorem traceProjection_positive_pairing (A : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    0 ≤ (normalizedTrace (star X * matrixTraceProjection A X)).re := by
  have he : normalizedTrace (star X * matrixTraceProjection A X) =
      normalizedTrace (star (matrixTraceProjection A X) * matrixTraceProjection A X) := by
    rw [traceProjection_self_adjoint, matrixTraceProjection_idem]
  rw [he, normalizedTrace_gram, Complex.ofReal_re]
  exact sq_nonneg _

namespace MatrixAbelianAtoms

variable {A : StarSubalgebra ℂ (CMatrix d)} (S : MatrixAbelianAtoms A) (B : StarSubalgebra ℂ (CMatrix d))

/-- The normalized-trace weight between two compressed atomic projections. -/
def compressedWeight (i j : Fin S.count) : ℝ :=
  (normalizedTrace (S.proj i * matrixTraceProjection B (S.proj j))).re

theorem compressedWeight_nonneg (i j : Fin S.count) : 0 ≤ S.compressedWeight B i j :=
  (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ (S.projection i).nonneg
    (matrixTraceProjection_nonneg B _ (S.projection j).nonneg))).1

theorem compressedWeight_symm (i j : Fin S.count) : S.compressedWeight B i j = S.compressedWeight B j i := by
  have h := traceProjection_self_adjoint B (S.proj i) (S.proj j)
  rw [← matrixTraceProjection_star, (S.projection i).isSelfAdjoint.star_eq,
    normalizedTrace_mul_comm] at h
  exact congrArg Complex.re h.symm

theorem compressedWeight_row (i : Fin S.count) : ∑ j, S.compressedWeight B i j = S.probability.mass i := by
  unfold compressedWeight
  rw [← Complex.re_sum, ← normalizedTrace_sum, ← Matrix.mul_sum, ← map_sum,
    S.total, matrixTraceProjection_one, mul_one]
  rfl

theorem compressedWeight_real (i j : Fin S.count) :
    normalizedTrace (S.proj i * matrixTraceProjection B (S.proj j)) = (S.compressedWeight B i j : ℂ) := by
  have h := normalizedTrace_mul_nonneg (S.proj i) (matrixTraceProjection B (S.proj j))
    (S.projection i).nonneg (matrixTraceProjection_nonneg B _ (S.projection j).nonneg)
  apply Complex.ext
  · rfl
  · simpa using (Complex.nonneg_iff.mp h).2.symm

/-- Compress conditional expectation to a reversible Markov kernel on the abelian atoms. -/
def compressedMarkov : FiniteReversibleMarkov S.probability where
  kernel i j := S.compressedWeight B i j / S.probability.mass i
  nonneg i j := div_nonneg (S.compressedWeight_nonneg B i j) (S.probability.mass_pos i).le
  row_sum i := by rw [← Finset.sum_div, S.compressedWeight_row, div_self (S.probability.mass_pos i).ne']
  balance i j := by
    rw [mul_div_cancel₀ _ (S.probability.mass_pos i).ne', mul_div_cancel₀ _ (S.probability.mass_pos j).ne']
    exact S.compressedWeight_symm B i j

theorem compressedMarkov_encode (f : Fin S.count → ℂ) :
    S.encode ((S.compressedMarkov B).action f) = matrixTraceProjection A (matrixTraceProjection B (S.encode f)) := by
  rw [S.traceProjection_formula]
  congr 1
  funext i
  rw [FiniteReversibleMarkov.action_apply, S.encode_apply, map_sum, Matrix.mul_sum, normalizedTrace_sum]
  simp only [map_smul, Matrix.mul_smul, normalizedTrace_smul, Finset.sum_div, S.trace_atom,
    S.compressedWeight_real]
  apply Finset.sum_congr rfl
  intro j _
  change (↑(S.compressedWeight B i j / S.probability.mass i) : ℂ) * f j = _
  rw [Complex.ofReal_div]
  ring

theorem compressedMarkov_positive : (S.compressedMarkov B).positive := by
  intro f
  rw [← S.encode_pairing, S.compressedMarkov_encode,
    matrixTraceProjection_pairing A _ _ (S.encode_mem f)]
  exact traceProjection_positive_pairing B (S.encode f)

theorem compressedMarkov_defect {δ : ℝ}
    (hcenter : ∀ X ∈ A, matrixOpNorm X ≤ 1 →
      hsNorm (matrixTraceProjection B X - matrixTraceProjection A (matrixTraceProjection B X)) ≤ δ)
    (f : Fin S.count → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    S.probability.norm ((S.compressedMarkov B).action ((S.compressedMarkov B).action f) -
      (S.compressedMarkov B).action f) ≤ δ := by
  rw [← S.encode_hsNorm, map_sub, S.compressedMarkov_encode, S.compressedMarkov_encode]
  let X := S.encode f
  have he : matrixTraceProjection A (matrixTraceProjection B (matrixTraceProjection A (matrixTraceProjection B X))) -
      matrixTraceProjection A (matrixTraceProjection B X) =
      matrixTraceProjection A (matrixTraceProjection B (matrixTraceProjection A (matrixTraceProjection B X) -
        matrixTraceProjection B X)) := by
    rw [map_sub, matrixTraceProjection_idem, map_sub]
  rw [he]
  have hb := hcenter X (S.encode_mem f) (S.encode_contraction f hf)
  rw [hsNorm_sub_comm] at hb
  exact (matrixTraceProjection_hsNorm_le A _).trans ((matrixTraceProjection_hsNorm_le B _).trans hb)

end MatrixAbelianAtoms

end PolyCounterexample.Normalization
