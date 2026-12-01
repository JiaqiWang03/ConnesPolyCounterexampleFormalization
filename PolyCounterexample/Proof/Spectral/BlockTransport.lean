module

public import PolyCounterexample.Proof.Spectral.ProjectionOrthogonalization
public import ThomGame.Analysis.MatrixALTDefectSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- The selected, rounded, and orthogonalized families together with all
bounds needed for block transport and correction. -/
structure OrthogonalFamilyData (U : Fin m → UnitaryMatrix d) (κ α γ a b : ℝ) where
  selected : SelectedProjectionFamily U κ α
  rounded : RoundedProjectionFamily selected γ
  V : Fin selected.n → CMatrix d
  initial_projection : ∀ i, IsStarProjection ((V i)ᴴ * V i)
  final_projection : ∀ i, IsStarProjection (V i * (V i)ᴴ)
  final_le : ∀ i, V i * (V i)ᴴ ≤ rounded.q i
  orthogonal : Pairwise (fun i j => ((V i)ᴴ * V i) * ((V j)ᴴ * V j) = 0)
  energy : (∑ i, matrixCoordinateEnergy U (V i)) ≤ b
  initial_energy : (∑ i, matrixCoordinateEnergy U ((V i)ᴴ * V i)) ≤ 4 * ∑ i, matrixCoordinateEnergy U (V i)
  bad_projection : IsStarProjection (1 - ∑ i, (V i)ᴴ * V i)
  bad_trace : matrixTraceReal d (1 - ∑ i, (V i)ᴴ * V i) ≤ α + 2^20 / κ^2 * Real.sqrt α + 7 * γ + 4 * a

theorem spectral_orthogonal_data (U : Fin m → UnitaryMatrix d) (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    Nonempty (OrthogonalFamilyData U (FilteringParameters.kappa lam) (FilteringParameters.alpha m lam theta)
      (FilteringParameters.gamma m lam theta) (FilteringParameters.a m lam theta) (FilteringParameters.b m lam theta)) := by
  obtain ⟨Q, B, V, hi, hf, hq, ho, he, hpe, hp0, ht⟩ :=
    spectral_projection_orthogonalization U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  exact ⟨⟨Q, B, V, hi, hf, hq, ho, he, hpe, hp0, ht⟩⟩

namespace OrthogonalFamilyData

variable {U : Fin m → UnitaryMatrix d} {κ α γ a b : ℝ} (D : OrthogonalFamilyData U κ α γ a b)

/-- The initial projection of a partial isometry in the orthogonal family. -/
def initial (i : Fin D.selected.n) : CMatrix d := (D.V i)ᴴ * D.V i

/-- Complete the initial projections by their orthogonal complement. -/
def partition : Option (Fin D.selected.n) → CMatrix d := matrixProjectionCompletion D.initial

/-- The total coordinate energy of the partial isometries. -/
def energySum : ℝ := ∑ i, matrixCoordinateEnergy U (D.V i)

theorem rank_le (i : Fin D.selected.n) : (D.initial i).rank ≤ (D.selected.F i).rank :=
  (matrixPartialIsometry_initial_rank_le (D.initial_projection i)
    (D.rounded.projection i) (D.final_le i)).trans (D.rounded.rank_le i)

theorem rank_gap (i : Fin D.selected.n) : (D.selected.F i).rank < 2 * (D.selected.P i).rank :=
  matrixProjectionImprovement_rank_lt_twice U (D.selected.selected i).1.1
    (D.selected.selected i).1.2.1 (D.selected.selected i).2.2.1

theorem weighted_trace : (∑ i : Fin D.selected.n,
    matrixTraceReal d ((D.selected.S i)^2 * (D.V i * (D.V i)ᴴ))) ≤ 3 * γ := by
  have hm : (∑ i : Fin D.selected.n, (normalizedTrace ((D.selected.S i)^2 * (D.V i * (D.V i)ᴴ))).re) ≤
      ∑ i : Fin D.selected.n, (normalizedTrace ((D.selected.S i)^2 * D.rounded.q i)).re := by
    apply Finset.sum_le_sum
    intro i _
    have hS := D.selected.R_projection.one_sub.nonneg.trans (D.selected.base_le i)
    exact normalizedTrace_mul_re_mono hS.isSelfAdjoint.sq_nonneg (D.final_le i)
  have h := hm.trans D.rounded.weighted
  simpa only [normalizedTrace_re, matrixTraceReal] using h

theorem leakage (hκ : 0 < κ) :
    (∑ i : Fin D.selected.n, matrixTraceReal d
      ((1 - matrixClosedLowSpectralCut (D.selected.S i) (κ / 512)) * (D.V i * (D.V i)ᴴ))) ≤
      3 * (512 / κ)^2 * γ :=
  matrixTraceReal_lowCut_complement_sum_le (fun i : Fin D.selected.n => D.selected.S i) _
    (fun i => D.selected.R_projection.one_sub.nonneg.trans (D.selected.base_le i))
    D.final_projection hκ D.weighted_trace

theorem partition_projection (i) : IsStarProjection (D.partition i) :=
  matrixProjectionCompletion_isStarProjection D.initial D.initial_projection D.orthogonal i

theorem partition_orthogonal : Pairwise (fun i j => D.partition i * D.partition j = 0) :=
  matrixProjectionCompletion_orthogonal D.initial D.initial_projection D.orthogonal

theorem partition_sum : ∑ i, D.partition i = 1 := matrixProjectionCompletion_sum D.initial

theorem exists_reducing_tuple : ∃ W : Fin m → UnitaryMatrix d,
    (∀ i j, Commute (D.partition i) (W j).val) ∧
    (∑ j, hsNorm ((W j).val - (U j).val)^2) ≤ 32 * (m : ℝ) * D.energySum := by
  obtain ⟨W, hred, hdist⟩ := exists_matrixPartition_reducing_tuple D.partition
    D.partition_projection D.partition_orthogonal D.partition_sum U
  have he := matrixCoordinateEnergy_orthogonal_completion_le U D.initial D.initial_projection D.orthogonal
  have hp := D.initial_energy
  refine ⟨W, hred, ?_⟩
  rw [hdist]
  have hE : (∑ i, matrixCoordinateEnergy U (D.partition i)) ≤ 8 * D.energySum := by
    change _ ≤ 8 * ∑ i, matrixCoordinateEnergy U (D.V i)
    dsimp only [partition, initial] at he ⊢
    linarith
  have hm := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 4 * m by positivity)
  nlinarith

theorem transported_half_expansion (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i : Fin D.selected.n)
    {q : CMatrix d} (hq : IsStarProjection q) (hqP : q ≤ D.initial i)
    (hqrank : 2 * q.rank ≤ (D.initial i).rank) :
    κ / 512 * matrixTraceReal d q -
      3 * matrixTraceReal d ((1 - matrixClosedLowSpectralCut (D.selected.S i) (κ / 512)) *
        (D.V i * (D.V i)ᴴ)) ≤ matrixCoordinateEnergy U (D.V i * q * (D.V i)ᴴ) := by
  let y := D.V i * q * (D.V i)ᴴ
  have hy : IsStarProjection y := matrixPartialIsometry_transport_projection (D.initial_projection i) hq rfl hqP
  have hr : y.rank = q.rank := matrixPartialIsometry_transport_rank (D.initial_projection i) hq rfl hqP
  have hlt : y.rank < (D.selected.P i).rank := by
    rw [hr]
    have := D.rank_le i
    have := D.rank_gap i
    omega
  have hS := D.selected.R_projection.one_sub.nonneg.trans (D.selected.base_le i)
  have he := matrixALTSelection_compression_expansion U hS D.selected.R_projection
    (D.selected.base_le i) hκ hκ1 (D.selected.selected i).2.1 hy hlt
  have ht : matrixTraceReal d y = matrixTraceReal d q :=
    matrixTraceReal_partialIsometry_transport d (D.initial_projection i) hq rfl hqP
  have hl := matrixTraceReal_projection_mul_mono d
    (matrixClosedLowSpectralCut_isStarProjection (D.selected.S i) (κ / 512)).one_sub
    (matrixProjection_conjugate_le_gram hq (D.V i))
  rw [ht] at he
  linarith

/-- The low-spectral leakage and transport error associated with one block. -/
def blockError (W : Fin m → UnitaryMatrix d) (i : Fin D.selected.n) : ℝ :=
  matrixALTBlockError U W (matrixClosedLowSpectralCut (D.selected.S i) (κ / 512)) (D.V i)

theorem blockError_nonneg (W : Fin m → UnitaryMatrix d) (i : Fin D.selected.n) : 0 ≤ D.blockError W i :=
  matrixALTBlockError_nonneg U W (matrixClosedLowSpectralCut_isStarProjection _ _) (D.initial_projection i)

theorem reducing_half_expansion (W : Fin m → UnitaryMatrix d)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i : Fin D.selected.n)
    {q : CMatrix d} (hq : IsStarProjection q) (hqP : q ≤ D.initial i)
    (hqrank : 2 * q.rank ≤ (D.initial i).rank) :
    κ / 1024 * matrixTraceReal d q - D.blockError W i ≤ matrixCoordinateEnergy W q := by
  have he := D.transported_half_expansion hκ hκ1 i hq hqP hqrank
  have ht := matrixCoordinateEnergy_ALT_transport_le U W (D.initial_projection i) hq
  have hl := matrixTraceReal_projection_product_nonneg d
    (matrixClosedLowSpectralCut_isStarProjection (D.selected.S i) (κ / 512)).one_sub (D.final_projection i)
  unfold blockError matrixALTBlockError
  linarith

/-- Sum the block errors into the energy and spectral-leakage budget used
by the final matrix partition correction. -/
theorem blockError_sum_le (W : Fin m → UnitaryMatrix d) (hκ : 0 < κ)
    (hW : (∑ j, hsNorm ((W j).val - (U j).val)^2) ≤ 32 * (m : ℝ) * D.energySum) :
    (∑ i, D.blockError W i) ≤ 72 * D.energySum + 3 * 2^19 * γ / κ^2 := by
  have hV : (∑ i, (D.V i)ᴴ * D.V i) ≤ 1 :=
    (matrixProjection_sum D.initial D.initial_projection D.orthogonal).le_one
  have he := matrixALTIntertwiningDefect_sum_le U W D.V hV
  simp_rw [hsNorm_sub_comm (U _).val (W _).val] at he
  have hw := mul_le_mul_of_nonneg_left hW (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (lazyMarkovWeight_nonneg m))
  have hc : 8 * lazyMarkovWeight m * (32 * (m : ℝ) * D.energySum) = 64 * D.energySum := by
    calc
      _ = 256 * (lazyMarkovWeight m * m) * D.energySum := by ring
      _ = _ := by rw [lazyMarkovWeight_mul_card]; ring
  rw [hc] at hw
  have hl := D.leakage hκ
  unfold blockError matrixALTBlockError
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoeff : 2 * (3 * (512 / κ)^2 * γ) = 3 * 2^19 * γ / κ^2 := by ring
  change _ ≤ 72 * (∑ i, matrixCoordinateEnergy U (D.V i)) + _
  dsimp only [energySum] at hw
  nlinarith

end OrthogonalFamilyData

end PolyCounterexample.Spectral
