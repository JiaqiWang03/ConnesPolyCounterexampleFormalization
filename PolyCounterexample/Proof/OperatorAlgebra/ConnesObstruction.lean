module

public import PolyCounterexample.Proof.OperatorAlgebra.ConnesBridge
public import PolyCounterexample.Proof.Quartic.MatrixPositive
public import PolyCounterexample.Proof.Quartic.FactorWitness
public import PolyCounterexample.Proof.Quartic.OperatorWitness
public import PolyCounterexample.Proof.Matrix.FoundationBridge
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel Quartic
open scoped ComplexOrder

/-- The original quartic polynomial has nonnegative normalized trace on selfadjoint matrix tuples. -/
theorem original_quartic_cstar_positive (d : ℕ) (hd : 0 < d) (X : Fin 37 → Mat d)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    0 ≤ (normalizedTrace (multiEval X (complexify37 fFour))).re := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let Y := (matrixEquiv d).symm ∘ X
  have hY : ∀ i, star (Y i) = Y i := by
    intro i
    change star ((matrixEquiv d).symm (X i)) = _
    rw [← map_star,(hX i).star_eq]
    rfl
  have hb := (quartic_matrix_positive d Y hY).2.2
  have he : matrixEquiv d ∘ Y = X := by funext i; exact (matrixEquiv d).apply_symm_apply (X i)
  have hm := multiEval_map (matrixEquiv d).toAlgEquiv.toAlgHom Y (complexify37 fFour)
  change matrixEquiv d (multiEval Y (complexify37 fFour)) = multiEval (matrixEquiv d ∘ Y) (complexify37 fFour) at hm
  rw [he] at hm
  have heq : normalizedTrace (multiEval X (complexify37 fFour)) =
      ThomGame.Analysis.normalizedTrace (evalGaussian Y fFour) := by
    rw [← hm,matrixEquiv_trace]
    rfl
  rw [heq]
  linarith

/-- The original group `Lambda` is not Connes embeddable, by the quartic trace obstruction. -/
theorem original_lambda_not_connesEmbeddable : ¬ ConnesEmbeddable Lambda := by
  apply not_connesEmbeddable_of_polynomial (complexify37 fFour) original_quartic_cstar_positive operatorTuple37
    (fun j => (quartic_negative.2.1 j).1) operatorTuple37_selfadjoint
  have hn := fFour_operator_negative
  change regularTrace (multiEval operatorTuple37 (complexify37 fFour)) = -1 at hn
  rw [hn]
  norm_num

/-- The specified free-product factor group is not Connes embeddable, by the quartic trace obstruction. -/
theorem original_factor_not_connesEmbeddable : ¬ ConnesEmbeddable FactorGroup := by
  apply not_connesEmbeddable_of_polynomial (complexify37 fFour) original_quartic_cstar_positive factorTuple37
    (fun j => (factor_quartic_negative.1 j).1) factorTuple37_selfadjoint
  have hn := factor_fFour_negative
  change regularTrace (multiEval factorTuple37 (complexify37 fFour)) = -1 at hn
  rw [hn]
  norm_num

/-- Both original groups satisfy the packaged Connes-embedding obstruction. -/
theorem original_connes_obstruction : OriginalConnesObstruction :=
  ⟨original_lambda_not_connesEmbeddable,original_factor_not_connesEmbeddable⟩

end PolyCounterexample
