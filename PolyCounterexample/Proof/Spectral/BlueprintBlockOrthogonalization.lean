module

public import PolyCounterexample.Proof.Spectral.BlueprintBlockCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Pass from a selected projection family to the corrected doubled unitary
tuple and its scalar-gap partition. -/
theorem blueprint_blocks_of_selection {d : ℕ} [NeZero d] {U : Fin 375 → UnitaryMatrix d}
    {γ t T : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hγκ : γ ≤ (1/192)/1024)
    (hγt : γ ≤ t^8) (hsmall : 9 * γ^32 ≤ γ^16) (hT : 1 ≤ T)
    (hbudget : 2 * (2^8 * γ^2) + 8 * Real.exp (4*T) * Real.sqrt (2^8 * γ^2) / t^8 +
      64 * T^(-(1 / 2 : ℝ)) ≤ 512 * t^4)
    (Q : SelectedProjectionFamily U (1/192) (γ^32)) :
    ∃ V : Fin (375 + 375) → UnitaryMatrix d,
      Nonempty (MatrixScalarGapPartition V ((2 : ℝ)^44)⁻¹) ∧
      (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ 2^83 * t^4 := by
  obtain ⟨B⟩ := exists_rounded_projection_family Q (by norm_num) (by norm_num)
    (by positivity) hγ (hγκ.trans (by norm_num)) hγκ hsmall
  have he : (∑ i, matrixCoordinateEnergy U (B.q i)) ≤ 2^8 * γ^2 :=
    B.energy.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  obtain ⟨V, hi, hf, hq, ho, hv, hp, hc⟩ := exists_matrixOrthogonalFamily_ALT_3_14
    (a := t^8) B.projection U (B.mass.trans (by norm_num)) he (by positivity) hT
  rw [matrixFamilyCoverageDefect_orthogonal _ hi ho] at hc
  have hcov := B.coverage
  have hbad : matrixTraceReal d (1 - ∑ i, (V i)ᴴ * V i) ≤
      γ^32 + 2^20 / (1/192)^2 * Real.sqrt (γ^32) + 7*γ + 4*t^8 := by
    rw [show matrixTraceReal d (1 - ∑ i, (V i)ᴴ * V i) =
      (normalizedTrace (1 - ∑ i, (V i)ᴴ * V i)).re from (normalizedTrace_re _).symm]
    linarith
  let D : OrthogonalFamilyData U (1/192) (γ^32) γ (t^8) (512*t^4) :=
    ⟨Q, B, V, hi, hf, hq, ho, hv.trans hbudget, hp,
      (matrixOrthogonalSum_projection _ hi ho).one_sub, hbad⟩
  have ht84 : t^8 ≤ t^4 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  apply blueprint_block_correction D D.energy (hγt.trans ht84)
  have hγ1 : γ ≤ 1 := hγκ.trans (by norm_num)
  have h32 : γ^32 ≤ γ^3 := pow_le_pow_of_le_one hγ.le hγ1 (by decide)
  have h16 : γ^16 ≤ γ^4 := pow_le_pow_of_le_one hγ.le hγ1 (by decide)
  have hs : Real.sqrt (γ^32) = γ^16 := by
    rw [show γ^32 = (γ^16)^2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : γ^2 ≤ ((1/192)/1024)^2 := pow_le_pow_left₀ hγ.le hγκ 2
  have h3 : γ^3 ≤ ((1/192)/1024)^2 * γ := by
    calc γ^3 = γ^2 * γ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right h2 hγ.le
  have h4 : γ^4 ≤ ((1/192)/1024)^3 * γ := by
    calc γ^4 = γ^3 * γ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le hγκ 3) hγ.le
  refine D.bad_trace.trans ?_
  rw [hs]
  norm_num at h3 h4 ⊢
  linarith only [h32, h16, h3, h4, hγt, ht84, hγ]

end PolyCounterexample.Spectral
