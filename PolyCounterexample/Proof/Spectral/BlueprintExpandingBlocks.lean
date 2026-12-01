module

public import PolyCounterexample.Spec.SectionThree
public import PolyCounterexample.Proof.Spectral.BlueprintBlockSelection
public import PolyCounterexample.Proof.Spectral.BlueprintBlockOrthogonalization
public import PolyCounterexample.Proof.Spectral.BlueprintBlockParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Lemma 3.4, with the unital positive trace-preserving filter of the revised manuscript. -/
theorem blueprint_expanding_blocks : BlueprintExpandingBlocks := by
  intro d _ U t ht ht71 γ Φ hunit hpos htrace hfilter
  have hγ : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  have hγκ : γ ≤ (1/192)/1024 := (blueprint_block_gamma_le_kappa_div_1024 ht ht71).trans
    (by norm_num)
  obtain ⟨Q⟩ := blueprint_selected_projection_family U Φ hunit hpos htrace hγ
    (hγκ.trans (by norm_num)) (by simpa only [matrixMarkovEnergy_eq_coordinate] using hfilter)
  apply blueprint_blocks_of_selection ht (ht71.trans (by norm_num)) hγ hγκ
    (blueprint_block_gamma_le_t_eighth ht ht71)
    (blueprint_block_nine_gamma32_le_gamma16 ht ht71) (T := (t^8)⁻¹ / 16) _
    (blueprint_block_energy_rhs_le ht ht71) Q
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
  exact (show (1 : ℝ)*16 ≤ 2^568 by
    exact (by norm_num : (1 : ℝ)*16 ≤ 2^4) |>.trans
      (pow_le_pow_right₀ (by norm_num) (by decide))).trans (blueprint_block_L_lower ht ht71)

end PolyCounterexample.Spectral
