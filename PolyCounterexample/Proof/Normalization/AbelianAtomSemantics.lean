module

public import PolyCounterexample.Proof.Normalization.AbelianAtoms
public import ThomGame.Analysis.MatrixScalarCornerMass
public import ThomGame.Analysis.MatrixScalarDiagonalExpectation
public import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization.MatrixAbelianAtoms

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
variable {d : ℕ} [NeZero d] {A : StarSubalgebra ℂ (CMatrix d)} (S : MatrixAbelianAtoms A)

/-- The probability distribution induced by normalized traces of the atomic projections. -/
def probability : FiniteProbability S.count where
  mass i := (normalizedTrace (S.proj i)).re
  mass_pos i := matrixProjection_trace_re_pos (S.projection i) (S.nonzero i)
  total := by
    rw [← Complex.re_sum, ← normalizedTrace_sum, S.total, normalizedTrace_one, Complex.one_re]

/-- Encode atomic coefficient functions as matrices in the abelian star algebra. -/
def encode : (Fin S.count → ℂ) →⋆ₐ[ℂ] CMatrix d :=
  matrixPartitionScalarHom S.proj S.projection S.orthogonal S.total

theorem encode_apply (f : Fin S.count → ℂ) : S.encode f = ∑ i, f i • S.proj i := rfl

theorem scalarAlgebra_eq : matrixPartitionScalarAlgebra S.proj = A := by
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro X ⟨i, rfl⟩
    exact S.mem i
  · intro X hX
    obtain ⟨c, rfl⟩ := S.spans X hX
    exact matrixPartitionScalarSum_mem S.proj c

theorem encode_mem (f : Fin S.count → ℂ) : S.encode f ∈ A := by
  rw [S.encode_apply]
  exact A.sum_mem (fun i _ => A.smul_mem (S.mem i) (f i))

theorem encode_injective : Function.Injective S.encode := by
  intro f g h
  funext i
  apply smul_left_injective ℂ (S.nonzero i)
  have hh := congrArg (fun X => S.proj i * X) h
  change S.proj i * matrixPartitionScalarSum S.proj f = S.proj i * matrixPartitionScalarSum S.proj g at hh
  simpa only [matrixPartitionScalarSum_block_left S.proj S.projection S.orthogonal] using hh

theorem encode_norm (f : Fin S.count → ℂ) : matrixOpNorm (S.encode f) = ‖f‖ :=
  NonUnitalStarAlgHom.norm_map S.encode S.encode_injective f

theorem encode_contraction (f : Fin S.count → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : matrixOpNorm (S.encode f) ≤ 1 := by
  rw [S.encode_norm]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf

theorem coefficients_contraction (f : Fin S.count → ℂ) (hf : matrixOpNorm (S.encode f) ≤ 1) :
    ∀ i, ‖f i‖ ≤ 1 := by
  rw [S.encode_norm] at hf
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hf

theorem trace_atom (i : Fin S.count) : normalizedTrace (S.proj i) = (S.probability.mass i : ℂ) :=
  (normalizedTrace_selfAdjoint_real (S.projection i).isSelfAdjoint).symm

theorem encode_trace (f : Fin S.count → ℂ) : normalizedTrace (S.encode f) = S.probability.integral f := by
  simp only [S.encode_apply, normalizedTrace_sum, normalizedTrace_smul, S.trace_atom, FiniteProbability.integral]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem encode_pairing (f g : Fin S.count → ℂ) :
    normalizedTrace (star (S.encode f) * S.encode g) = S.probability.pairing f g := by
  rw [← map_star, ← map_mul, S.encode_trace]
  unfold FiniteProbability.integral FiniteProbability.pairing
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def]
  ring

theorem encode_hsNorm_sq (f : Fin S.count → ℂ) : hsNorm (S.encode f)^2 = S.probability.normSq f := by
  have hh := congrArg Complex.re (S.encode_pairing f f)
  rw [normalizedTrace_gram, Complex.ofReal_re, S.probability.pairing_self] at hh
  exact hh

theorem encode_hsNorm (f : Fin S.count → ℂ) : hsNorm (S.encode f) = S.probability.norm f := by
  rw [FiniteProbability.norm, ← S.encode_hsNorm_sq, Real.sqrt_sq (hsNorm_nonneg _)]

theorem traceProjection_formula (X : CMatrix d) :
    matrixTraceProjection A X = S.encode (fun i => normalizedTrace (S.proj i * X) / normalizedTrace (S.proj i)) := by
  have h := matrixPartitionScalarExpectation_eq_traceProjection S.proj S.projection S.orthogonal S.total X
  rw [S.scalarAlgebra_eq] at h
  exact h.symm

end PolyCounterexample.Normalization.MatrixAbelianAtoms
