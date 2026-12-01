module

public import PolyCounterexample.Proof.Spectral.ConjugationError
public import PolyCounterexample.Proof.Certificates.IntegerData.ApproximateIdentities
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis ThomGame.Word IntegerRelations
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d]

/-- The unitary representation given by conjugation on matrix Hilbert space. -/
def conjugationHom : UnitaryMatrix d →*
    (FiniteMatrixHilbert d ≃ₗᵢ[ℂ] FiniteMatrixHilbert d) where
  toFun := matrixConjugationHilbertEquiv
  map_one' := by
    ext ξ
    obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
    change finiteMatrixHilbertEquiv d (matrixUnitaryConjugation 1 X) =
      finiteMatrixHilbertEquiv d X
    congr 1
    simp
  map_mul' U V := by
    ext ξ
    obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
    change finiteMatrixHilbertEquiv d (matrixUnitaryConjugation (U * V) X) =
      finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U (matrixUnitaryConjugation V X))
    congr 1
    simp [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.mul_val, star_mul, mul_assoc]

theorem eval_hom {α G K : Type*} [Group G] [Group K]
    (φ : G →* K) (xs : α → G) (w : ThomGame.Word α) :
    φ (eval xs w) = eval (fun i => φ (xs i)) w := by
  induction w with
  | nil => simp
  | cons letter w ih =>
    obtain ⟨i, sign⟩ := letter
    change φ (eval xs ([(i, sign)] ++ w)) = eval _ ([(i, sign)] ++ w)
    rw [eval_append, map_mul, eval_append, ih]
    congr 1
    cases sign <;> simp [eval, FreeGroup.lift_mk]

/-- Apply the conjugation representation to a tuple of unitary generators. -/
def conjugationTuple (U : Fin 6 → UnitaryMatrix d) :
    Fin 6 → (FiniteMatrixHilbert d ≃ₗᵢ[ℂ] FiniteMatrixHilbert d) :=
  fun i => conjugationHom (U i)

theorem conjugation_word (U : Fin 6 → UnitaryMatrix d) (w : SignedWord) :
    conjugationHom (eval U w) = eval (conjugationTuple U) w :=
  eval_hom conjugationHom U w

theorem conjugation_inner_error (U V : UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    |(inner ℂ (finiteMatrixHilbertEquiv d X)
        (conjugationHom U (finiteMatrixHilbertEquiv d X))).re -
      (inner ℂ (finiteMatrixHilbertEquiv d X)
        (conjugationHom V (finiteMatrixHilbertEquiv d X))).re| ≤
      2 * unitaryDist U V := by
  let ξ := finiteMatrixHilbertEquiv d X
  have hξ : ‖ξ‖ ≤ 1 := (finiteMatrixHilbert_norm d X).le.trans
    ((hsNorm_le_matrixOpNorm X).trans hX)
  have hd : 0 ≤ unitaryDist U V := hsNorm_nonneg _
  have he : ‖conjugationHom U ξ - conjugationHom V ξ‖ ≤ 2 * unitaryDist U V := by
    change ‖finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U X) -
      finiteMatrixHilbertEquiv d (matrixUnitaryConjugation V X)‖ ≤ _
    rw [← map_sub, finiteMatrixHilbert_norm]
    exact (conjugation_error U V X).trans (by nlinarith)
  have hh := norm_inner_le_norm (𝕜 := ℂ) ξ (conjugationHom U ξ - conjugationHom V ξ)
  have hr := Complex.abs_re_le_norm (inner ℂ ξ (conjugationHom U ξ - conjugationHom V ξ))
  have hp : ‖ξ‖ * ‖conjugationHom U ξ - conjugationHom V ξ‖ ≤ 2 * unitaryDist U V := by
    calc
      _ ≤ 1 * (2 * unitaryDist U V) :=
        mul_le_mul hξ he (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  simpa only [inner_sub_right, Complex.sub_re] using hr.trans (hh.trans hp)

end PolyCounterexample.Spectral
