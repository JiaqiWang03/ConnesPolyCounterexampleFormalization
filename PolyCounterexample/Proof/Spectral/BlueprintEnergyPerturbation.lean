module

public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
public import ThomGame.Analysis.MatrixDoubledCompressionEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator

private theorem sqrt_sum_sq_add {m : ℕ} (a b : Fin m → ℝ) :
    Real.sqrt (∑ j, (a j + b j)^2) ≤
      Real.sqrt (∑ j, (a j)^2) + Real.sqrt (∑ j, (b j)^2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  linarith [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b]

private theorem edit_commutator_norm {d : ℕ} (U V : UnitaryMatrix d)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (V.val * X - X * V.val) ≤
      hsNorm (U.val * X - X * U.val) + 2 * hsNorm (V.val - U.val) := by
  let D := V.val - U.val
  have h1 := (hsNorm_mul_le_left X D).trans
    (mul_le_mul_of_nonneg_right hX (hsNorm_nonneg D))
  have h2 := (hsNorm_mul_le_right D X).trans
    (mul_le_mul_of_nonneg_left hX (hsNorm_nonneg D))
  have h3 := hsNorm_add_le (D * X) (-(X * D))
  rw [hsNorm_neg] at h3
  have he : V.val * X - X * V.val = (U.val * X - X * U.val) + (D * X + -(X * D)) := by
    dsimp only [D]; noncomm_ring
  rw [he]
  exact (hsNorm_add_le _ _).trans (by change _ ≤ _ + 2 * hsNorm D; linarith)

/-- Moving the unitaries changes the square root of the Dirichlet energy by at most their
root mean squared Hilbert--Schmidt displacement on every operator-norm contraction. -/
theorem blueprint_energy_edit_one_sided {d m : ℕ} [NeZero d] [NeZero m]
    (U V : Fin m → UnitaryMatrix d) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixMarkovEnergy V X) ≤ Real.sqrt (matrixMarkovEnergy U X) +
      Real.sqrt ((m : ℝ)⁻¹ * ∑ j, hsNorm ((V j).val - (U j).val)^2) := by
  let a := fun j ↦ hsNorm ((U j).val * X - X * (U j).val)
  let b := fun j ↦ hsNorm ((V j).val - (U j).val)
  have hterm := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    pow_le_pow_left₀ (hsNorm_nonneg _) (edit_commutator_norm (U j) (V j) X hX) 2)
  have hs := (Real.sqrt_le_sqrt hterm).trans (sqrt_sum_sq_add a (fun j ↦ 2 * b j))
  have hsum : (∑ j, (2 * b j)^2) = 4 * ∑ j, (b j)^2 := by
    simp only [mul_pow, ← Finset.mul_sum]; norm_num
  rw [hsum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num] at hs
  rw [matrixMarkovEnergy_eq_coordinate, matrixMarkovEnergy_eq_coordinate,
    matrixCoordinateEnergy, matrixCoordinateEnergy, Real.sqrt_mul (lazyMarkovWeight_nonneg m),
    Real.sqrt_mul (lazyMarkovWeight_nonneg m)]
  have hw : Real.sqrt (lazyMarkovWeight m) * 2 = Real.sqrt (m : ℝ)⁻¹ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (lazyMarkovWeight_nonneg m)]
    congr 1
    unfold lazyMarkovWeight
    field_simp <;> norm_num
  rw [Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ)⁻¹), ← hw, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

/-- Equation `eq:syncperturbation` after the expanding-block correction. -/
theorem blueprint_sync_perturbation {d : ℕ} [NeZero d] (U : Fin 375 → UnitaryMatrix d)
    (V : Fin (375 + 375) → UnitaryMatrix d) (t : ℝ)
    (hV : ∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2 ≤ 2^83 * t^4)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    |Real.sqrt (matrixMarkovEnergy V X) - Real.sqrt (matrixMarkovEnergy U X)| ≤ 2^42 * t^2 := by
  let W := Fin.append U U
  have he : matrixMarkovEnergy W X = matrixMarkovEnergy U X := by
    rw [matrixMarkovEnergy_eq_coordinate, matrixMarkovEnergy_eq_coordinate,
      matrixCoordinateEnergy_append]; ring
  have hp := blueprint_energy_edit_one_sided W V X hX
  have hm := blueprint_energy_edit_one_sided V W X hX
  rw [he] at hp hm
  have hc (j) : hsNorm ((W j).val - (V j).val) = hsNorm ((V j).val - (W j).val) :=
    hsNorm_sub_comm _ _
  simp_rw [hc] at hm
  have hb : Real.sqrt (((375+375 : ℕ) : ℝ)⁻¹ * ∑ j, hsNorm ((V j).val - (W j).val)^2) ≤
      2^42 * t^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (((375+375 : ℕ) : ℝ)⁻¹) * (2^83 * t^4) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ _ := by
        ring_nf
        nlinarith [show 0 ≤ t^4 by positivity]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PolyCounterexample.Spectral
