module

public import PolyCounterexample.Spec.CentralPartition
public import PolyCounterexample.Proof.Normalization.AbelianPartitionAlgebra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d]

/-- Transfer the finite Markov partition estimate to a commutative matrix star algebra. -/
theorem abelian_partition_approximation (A B : StarSubalgebra ℂ (CMatrix d))
    (hcomm : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1)
    (hcenter : ∀ X ∈ A, matrixOpNorm X ≤ 1 →
      hsNorm (matrixTraceProjection B X - matrixTraceProjection A (matrixTraceProjection B X)) ≤ ζ^12 / 2^42) :
    ∃ C : StarSubalgebra ℂ (CMatrix d), C ≤ A ∧
      ∀ X ∈ A, matrixOpNorm X ≤ 1 → hsNorm (matrixTraceProjection B X - matrixTraceProjection C X) ≤ 2 * ζ := by
  obtain ⟨S⟩ := exists_matrixAbelianAtoms A hcomm
  obtain ⟨s, hs⟩ := markov_partition_estimate S.count S.probability (S.compressedMarkov B)
    (S.compressedMarkov_positive B) ζ hζ hζ₁ (S.compressedMarkov_defect B hcenter)
  refine ⟨S.partitionAlgebra s, S.partitionAlgebra_le s, ?_⟩
  intro X hX hnX
  obtain ⟨f, hfX⟩ := S.spans X hX
  change S.encode f = X at hfX
  have hf : ∀ i, ‖f i‖ ≤ 1 := S.coefficients_contraction f (by rwa [hfX])
  have hnorm := hs f hf
  rw [← S.encode_hsNorm, map_sub, S.compressedMarkov_encode, S.encodeAverage_eq_projection, hfX] at hnorm
  have htri := hsNorm_add_le
    (matrixTraceProjection B X - matrixTraceProjection A (matrixTraceProjection B X))
    (matrixTraceProjection A (matrixTraceProjection B X) - matrixTraceProjection (S.partitionAlgebra s) X)
  rw [sub_add_sub_cancel] at htri
  have hδ : ζ^12 / 2^42 ≤ ζ := by
    have hpower : ζ^11 ≤ 1 := pow_le_one₀ hζ.le hζ₁.le
    have hmul := mul_le_mul_of_nonneg_left hpower hζ.le
    norm_num at ⊢
    nlinarith
  have hclose := hcenter X hX hnX
  linarith

/-- Apply the abelian partition approximation to the center of the input algebra. -/
theorem central_partition_estimate : CentralPartitionEstimate := by
  intro d hd A B ζ hζ hζ₁ hcenter
  apply abelian_partition_approximation (starSubalgebraCenter A) B _ hζ hζ₁ hcenter
  intro X hX Y hY
  have hy := (mem_starSubalgebraCenter_iff A Y).mp hY
  have hx := (mem_starSubalgebraCenter_iff A X).mp hX
  exact hy.2 X hx.1

end PolyCounterexample.Normalization
