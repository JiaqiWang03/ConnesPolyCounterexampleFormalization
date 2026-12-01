module

public import PolyCounterexample.Proof.Matrix.LargePenalty
public import PolyCounterexample.Proof.Rigidity.CorrectedTuple
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open scoped ComplexOrder

/-- Normalized trace commutes with finite sums. -/
theorem normalizedTrace_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Mat d) :
    normalizedTrace (∑ i ∈ s, A i) = ∑ i ∈ s, normalizedTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalizedTrace, Matrix.trace]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, normalizedTrace_add, ih]

/-- Expands the normalized trace of the fixed polynomial into signal and penalty terms. -/
theorem polynomial_trace_identity {d : ℕ} (hd : 0 < d) (xs : Fin 6 → Mat d)
    (hsa : ∀ j, IsSelfAdjoint (xs j)) :
    (normalizedTrace (eval xs f)).re = -1+2*(normalizedTrace (FreeMonoid.lift xs omega)).re+
      (M:ℝ)*totalPenalty xs := by
  rw [f, eval_polynomial xs (fun j => (hsa j).star_eq)]
  rw [normalizedTrace_add, normalizedTrace_zsmul]
  simp only [normalizedTrace_add, normalizedTrace_neg,
    normalizedTrace_one hd, normalizedTrace_star, Complex.add_re, Complex.neg_re,
    Complex.one_re, Complex.star_def, Complex.conj_re, totalPenalty, penaltyPart,
    zsmul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  ring

/-- The concrete matrix equivalence preserves normalized traces of evaluated words. -/
theorem matrixEquiv_word_trace {d : ℕ} (A : Fin 6 → ThomGame.Analysis.CMatrix d) (w : Word) :
    normalizedTrace (FreeMonoid.lift (fun j => matrixEquiv d (A j)) w) =
      ThomGame.Analysis.normalizedTrace (Rounding.evalWord A w) := by
  have he := FreeMonoid.hom_map_lift (matrixEquiv d).toMonoidHom A w
  change matrixEquiv d (FreeMonoid.lift A w) = FreeMonoid.lift (fun j => matrixEquiv d (A j)) w at he
  rw [← he, matrixEquiv_trace, Rounding.evalWord_eq_lift A w]
  rfl

/-- The total matrix penalty agrees with the rounding penalty under the concrete equivalence. -/
theorem totalPenalty_matrixEquiv {d : ℕ} (hd : 0 < d) (A : Fin 6 → ThomGame.Analysis.CMatrix d) :
    totalPenalty (fun j => matrixEquiv d (A j)) = Rounding.roundingPenalty A (fun i => retainedPenalty i) := by
  have hw : List.ofFn retainedPenalty = penaltyWords := by decide
  unfold totalPenalty penaltyPart
  rw [← hw, ← List.ofFn_comp', List.sum_ofFn, normalizedTrace_finset_sum]
  simp only [Complex.re_sum]
  unfold Rounding.roundingPenalty
  apply Finset.sum_congr rfl
  intro k _
  rw [normalizedTrace_sub, normalizedTrace_sub, normalizedTrace_two hd, normalizedTrace_star,
    matrixEquiv_word_trace]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Rounding.wordPenalty]
  norm_num
  ring

end PolyCounterexample
