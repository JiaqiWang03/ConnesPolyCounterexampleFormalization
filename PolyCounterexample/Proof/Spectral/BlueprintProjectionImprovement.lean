module

public import ThomGame.Analysis.MatrixProjectionImprovementStep
public import ThomGame.Analysis.MatrixOrthogonalFamilyBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped MatrixOrder ComplexOrder

/-- The signed-sum estimate in the first paragraph of the expanding-block proof.
The trace loss has no factor depending on the number of projections. -/
theorem blueprint_bad_family_bound {d m : ℕ} [NeZero d] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Fin m → UnitaryMatrix d)
    (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (P : ι → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j ↦ P i * P j = 0))
    {a b : ℝ} (hb : 0 ≤ b)
    (hdist : ∀ X, matrixOpNorm X ≤ 1 →
      hsNorm (X - Φ X) ≤ Real.sqrt 192 * Real.sqrt (matrixCoordinateEnergy U X) + b)
    (hen : ∀ X, matrixOpNorm X ≤ 1 → Real.sqrt (matrixCoordinateEnergy U (Φ X)) ≤ b)
    (hbad : ∀ i, 384 * matrixCoordinateEnergy U (P i) + a * (normalizedTrace (P i)).re ≤
      hsNorm (P i - Φ (P i))^2 + 36 / a^2 * matrixCoordinateEnergy U (Φ (P i))) :
    a * (∑ i, (normalizedTrace (P i)).re) ≤ (2 + 36 / a^2) * b^2 := by
  let E := ∑ i, matrixCoordinateEnergy U (P i)
  let D := ∑ i, hsNorm (P i - Φ (P i))^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ matrixCoordinateEnergy_nonneg U _
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := matrixOrthogonalFamily_distance_bound U Φ P hP horth _ _
    (Real.sqrt_nonneg 192) hb hdist
  change Real.sqrt D ≤ Real.sqrt 192 * Real.sqrt E + b at h
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 h
  have hscale : (Real.sqrt 192 * Real.sqrt E)^2 = 192 * E := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE]
  have hD' : D ≤ 384 * E + 2 * b^2 := by
    nlinarith [Real.sq_sqrt hD, sq_nonneg (Real.sqrt 192 * Real.sqrt E - b)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hbad i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change 384 * E + _ ≤ D + _ at hsum
  have hout := matrixOrthogonalFamily_energy_bound U Φ P hP horth b hen
  linarith [mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ 36 / a^2)]

/-- The rounding in `eq:projectionimprovement` applies to the image of a projection
under a positive trace-preserving filter, without assuming the filter is a Markov power.
Ranks are expressed as normalized traces of projections. -/
theorem blueprint_projection_improvement {d m : ℕ} [NeZero m]
    (U : Fin m → UnitaryMatrix d) {P Y : CMatrix d} (hP : IsStarProjection P)
    (hY : Y.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (htrace : (normalizedTrace Y).re = (normalizedTrace P).re)
    (hdist : hsNorm (Y - P)^2 ≤ (normalizedTrace P).re / 16)
    (henergy : matrixCoordinateEnergy U Y ≤ a^2 * (normalizedTrace P).re / 576) :
    ∃ F : CMatrix d, IsStarProjection F ∧
      hsNorm (F - P)^2 ≤ 9 / 16 * (normalizedTrace P).re ∧
      1 / 3 * (normalizedTrace P).re ≤ (normalizedTrace F).re ∧
      (normalizedTrace F).re ≤ 5 / 3 * (normalizedTrace P).re ∧
      matrixCoordinateEnergy U F ≤ a * (normalizedTrace P).re := by
  obtain ⟨s, hs, hcut⟩ := exists_matrixSpectralCut_thirds_energy_le hY U
  let F := matrixSpectralCut Y s
  have hF : IsStarProjection F := matrixSpectralCut_isStarProjection hY.isHermitian s
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg P hP.nonneg)).1
  have hd : hsNorm (F - P)^2 ≤ 9 / 16 * (normalizedTrace P).re := by
    have h := matrixSpectralCut_distance_le hY.isHermitian hP s hs
    change hsNorm (F - P)^2 ≤ 9 * hsNorm (Y - P)^2 at h
    linarith
  have hrank := abs_le.mp ((matrixProjection_trace_difference_le hF hP).trans hd)
  have hb : Real.sqrt ((normalizedTrace P).re * matrixCoordinateEnergy U Y) ≤
      a * (normalizedTrace P).re / 6 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left henergy ht, sq_nonneg (a * (normalizedTrace P).re)]
  rw [htrace] at hcut
  change matrixCoordinateEnergy U F ≤ _ at hcut
  exact ⟨F, hF, hd, by linarith [hrank.1], by linarith [hrank.2], by linarith⟩

end PolyCounterexample.Spectral
