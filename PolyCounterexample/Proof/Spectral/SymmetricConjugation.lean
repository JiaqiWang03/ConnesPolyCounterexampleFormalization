module

public import PolyCounterexample.Proof.Spectral.FinitePairRepresentatives
public import PolyCounterexample.Proof.Spectral.ConjugationError
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Certificate FinitePair

/-- The midpoint of two vectors, scaled over the complex numbers. -/
def halfSum {H : Type*} [AddCommGroup H] [Module ℂ H] (a b : H) : H := (1 / 2 : ℂ) • (a + b)

theorem halfSum_distance {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a b c : H) (η : ℝ) (ha : ‖a - c‖ ≤ η) (hb : ‖b - c‖ ≤ η) :
    ‖halfSum a b - c‖ ≤ η := by
  have he : halfSum a b - c = (1 / 2 : ℂ) • ((a - c) + (b - c)) := by
    unfold halfSum
    module
  rw [he, norm_smul]
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hn]
  have ht := norm_add_le (a - c) (b - c)
  linarith

variable {d : ℕ} [NeZero d]

local instance : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _

/-- Conjugation by a unitary matrix as a continuous linear operator. -/
def conjugationOperator (U : UnitaryMatrix d) : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  (matrixConjugationHilbertEquiv U).toLinearIsometry.toContinuousLinearMap

@[simp] theorem conjugationOperator_apply (U : UnitaryMatrix d) (X : CMatrix d) :
    conjugationOperator U (finiteMatrixHilbertEquiv d X) =
      finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U X) := rfl

theorem conjugationOperator_mul (U V : UnitaryMatrix d) :
    conjugationOperator (U * V) = conjugationOperator U * conjugationOperator V := by
  apply ContinuousLinearMap.ext
  intro ξ
  obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
  simp only [mul_apply_eq_comp, conjugationOperator_apply]
  congr 1
  simp only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.mul_val, star_mul, mul_assoc]

theorem conjugationOperator_inverse (U : UnitaryMatrix d) :
    conjugationOperator U⁻¹ = star (conjugationOperator U) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (matrixConjugationHilbertEquiv U).adjoint_eq_symm.symm

@[simp] theorem conjugationOperator_one : conjugationOperator (1 : UnitaryMatrix d) = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
  simp [conjugationOperator_apply, matrixUnitaryConjugation_apply]

theorem conjugationOperator_error (U V : UnitaryMatrix d) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    ‖conjugationOperator U (finiteMatrixHilbertEquiv d X) -
      conjugationOperator V (finiteMatrixHilbertEquiv d X)‖ ≤ 2 * unitaryDist U V := by
  rw [conjugationOperator_apply, conjugationOperator_apply, ← map_sub, finiteMatrixHilbert_norm]
  exact (conjugation_error U V X).trans
    (by
      simpa only [mul_one, unitaryDist] using
        (mul_le_mul_of_nonneg_left hX (mul_nonneg (by norm_num) (hsNorm_nonneg _))))

/-- Average conjugation by the two representatives of a group element. -/
def symmetricConjugation {r : ℕ} (V : Input r (UnitaryMatrix d)) (g : GroupData r) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  halfSum (conjugationOperator (V.representative g false))
    (conjugationOperator (V.representative g true))

theorem symmetricConjugation_apply {r : ℕ} (V : Input r (UnitaryMatrix d)) (g : GroupData r)
    (ξ : FiniteMatrixHilbert d) :
    symmetricConjugation V g ξ = halfSum
      (conjugationOperator (V.representative g false) ξ)
      (conjugationOperator (V.representative g true) ξ) := rfl

theorem symmetricConjugation_star {r : ℕ} (V : Input r (UnitaryMatrix d)) (g : GroupData r) :
    symmetricConjugation V g⁻¹ = star (symmetricConjugation V g) := by
  simp only [symmetricConjugation, halfSum, Input.representative_inverse,
    Bool.not_false, Bool.not_true, conjugationOperator_inverse, star_smul, star_add,
    star_div₀, star_one, star_ofNat]
  rw [add_comm]

@[simp] theorem symmetricConjugation_one {r : ℕ} (V : Input r (UnitaryMatrix d)) :
    symmetricConjugation V 1 = 1 := by
  simp [symmetricConjugation, Input.representative, halfSum] <;> module

theorem symmetricConjugation_close {r : ℕ} (V : Input r (UnitaryMatrix d))
    (δ : ℝ) (hδ : 0 ≤ δ) (hV : V.Defects (matrixInvariantLength d) δ) (hr : r ≤ 3)
    (g : GroupData r) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    ‖symmetricConjugation V g (finiteMatrixHilbertEquiv d X) -
      conjugationOperator (V.normalValue g) (finiteMatrixHilbertEquiv d X)‖ ≤ 4096 * δ := by
  have hp (b : Bool) :
      ‖conjugationOperator (V.representative g b) (finiteMatrixHilbertEquiv d X) -
        conjugationOperator (V.normalValue g) (finiteMatrixHilbertEquiv d X)‖ ≤ 4096 * δ := by
    have hb := V.representative_close (matrixInvariantLength d) δ hδ hV hr g b
    change unitaryLength (V.representative g b * (V.normalValue g)⁻¹) ≤ 2048 * δ at hb
    have he := conjugationOperator_error (V.representative g b) (V.normalValue g) X hX
    rw [unitaryDist_eq_length] at he
    exact he.trans (by linarith)
  rw [symmetricConjugation_apply]
  exact halfSum_distance _ _ _ _ (hp false) (hp true)

/-- Bound the multiplicativity error of symmetric conjugation on unit
operator-norm matrices. -/
theorem symmetricConjugation_product_error {r : ℕ} (V : Input r (UnitaryMatrix d))
    (δ : ℝ) (hδ : 0 ≤ δ) (hV : V.Defects (matrixInvariantLength d) δ) (hr : r ≤ 3)
    (g h : GroupData r) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    ‖(symmetricConjugation V g * symmetricConjugation V h - symmetricConjugation V (g * h))
      (finiteMatrixHilbertEquiv d X)‖ ≤ 16384 * δ := by
  let ξ := finiteMatrixHilbertEquiv d X
  let T := conjugationOperator (V.normalValue (g * h)) ξ
  let P (b c : Bool) := conjugationOperator (V.representative g b)
    (conjugationOperator (V.representative h c) ξ)
  have hp (b c : Bool) : ‖P b c - T‖ ≤ 12288 * δ := by
    have hb := V.representative_product_close (matrixInvariantLength d) δ hδ hV hr g h b c
    change unitaryLength (V.representative g b * V.representative h c *
      (V.normalValue (g * h))⁻¹) ≤ 6144 * δ at hb
    have he := conjugationOperator_error (V.representative g b * V.representative h c)
      (V.normalValue (g * h)) X hX
    rw [unitaryDist_eq_length, conjugationOperator_mul, mul_apply_eq_comp] at he
    exact he.trans (by change _ ≤ 12288 * δ; linarith)
  have hmean : ‖halfSum (halfSum (P false false) (P false true))
      (halfSum (P true false) (P true true)) - T‖ ≤ 12288 * δ :=
    halfSum_distance _ _ _ _ (halfSum_distance _ _ _ _ (hp false false) (hp false true))
      (halfSum_distance _ _ _ _ (hp true false) (hp true true))
  have hprod : (symmetricConjugation V g * symmetricConjugation V h) ξ =
      halfSum (halfSum (P false false) (P false true))
        (halfSum (P true false) (P true true)) := by
    simp only [mul_apply_eq_comp, symmetricConjugation_apply, halfSum, map_smul, map_add, P]
    module
  have hclose := symmetricConjugation_close V δ hδ hV hr (g * h) X hX
  have ht := norm_sub_le_norm_sub_add_norm_sub ((symmetricConjugation V g * symmetricConjugation V h) ξ)
    T (symmetricConjugation V (g * h) ξ)
  rw [hprod, norm_sub_rev T] at ht
  change ‖(symmetricConjugation V g * symmetricConjugation V h) ξ -
    symmetricConjugation V (g * h) ξ‖ ≤ _
  rw [hprod]
  exact ht.trans (by linarith)

end PolyCounterexample.Spectral
