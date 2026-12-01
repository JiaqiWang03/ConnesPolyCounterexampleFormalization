module

public import PolyCounterexample.Spec.FiniteSpectral
public import PolyCounterexample.Proof.Spectral.FinitePairAverages
public import PolyCounterexample.Proof.Spectral.ThreeAverageIdentity
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxRecDepth 3000

namespace PolyCounterexample.Spectral

open Certificate.InvariantLength FiniteRelations ThomGame.Analysis ThomGame.Word
open scoped BigOperators

theorem range_five_sum {A : Type*} [AddCommMonoid A] (f : ZMod 5 → A) :
    ((List.range 5).map (fun n => f (n : ZMod 5))).sum = ∑ a, f a := by
  calc
    _ = (List.ofFn (fun i : Fin 5 => f (ZMod.finEquiv 5 i))).sum := rfl
    _ = ∑ i : Fin 5, f (ZMod.finEquiv 5 i) := List.sum_ofFn
    _ = _ := Equiv.sum_comp (ZMod.finEquiv 5).toEquiv f

theorem range_five_sum_nat {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ((List.range 5).map f).sum = ∑ a : ZMod 5, f a.val := by
  calc
    _ = (List.ofFn (fun i : Fin 5 => f (ZMod.finEquiv 5 i).val)).sum := rfl
    _ = ∑ i : Fin 5, f (ZMod.finEquiv 5 i).val := List.sum_ofFn
    _ = _ := Equiv.sum_comp (ZMod.finEquiv 5).toEquiv (fun a => f a.val)

theorem list_sum_flatMap {A B : Type*} [AddMonoid B] (l : List A) (f : A → List B) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Identify three residue coordinates with functions on `Fin 3`. -/
def threeCoordinateEquiv : (ZMod 5 × ZMod 5 × ZMod 5) ≃ (Fin 3 → ZMod 5) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv t := by rcases t with ⟨a, b, c⟩; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

theorem three_coordinate_sum {A : Type*} [AddCommMonoid A] (f : (Fin 3 → ZMod 5) → A) :
    (∑ v, f v) = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  have he := Equiv.sum_comp threeCoordinateEquiv f
  simpa only [Fintype.sum_prod_type, threeCoordinateEquiv, Equiv.coe_fn_mk] using he.symm

theorem fifth_power_list_sum {G A : Type*} [Group G] [AddCommMonoid A]
    (a : G) (F : G → A) :
    ((List.range 5).map (fun n => F (a ^ n))).sum = ∑ t : ZMod 5, F (residuePower a t) := by
  have he := range_five_sum (fun t : ZMod 5 => F (residuePower a t))
  rw [← he]
  congr 1

theorem three_power_list_sum {G A : Type*} [Group G] [AddCommMonoid A]
    (a : Fin 3 → G) (F : G → A) :
    ((List.range 5).flatMap (fun i => (List.range 5).flatMap (fun j =>
      (List.range 5).map (fun k => F (a 0 ^ i * a 1 ^ j * a 2 ^ k))))).sum =
      ∑ v : Fin 3 → ZMod 5, F (residueBlock (List.finRange 3) a v) := by
  rw [three_coordinate_sum]
  simp only [list_sum_flatMap]
  rw [range_five_sum_nat]
  apply Finset.sum_congr rfl
  intro i _
  rw [range_five_sum_nat]
  apply Finset.sum_congr rfl
  intro j _
  rw [range_five_sum_nat]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp [residueBlock, residuePower, List.finRange_succ, mul_assoc]

variable {d : ℕ} [NeZero d]

theorem finite_word_list_sum (U : Generator → UnitaryMatrix d) :
    (averagingWords.map (fun w => symmetricUnitaryOperator (eval U w))).sum =
      (125 : ℂ) • (finiteXAverage U + finiteYAverage U + finiteZAverage U) := by
  have hx := fifth_power_list_sum (U x) symmetricUnitaryOperator
  have hy := fifth_power_list_sum (U y) symmetricUnitaryOperator
  have hz := three_power_list_sum (fun i => U (z i)) symmetricUnitaryOperator
  simp only [averagingWords, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
    List.map_replicate, List.sum_replicate, List.map_map, Function.comp_def,
    eval_replicate, List.map_flatMap, eval_append]
  rw [hx, hy, hz]
  simp only [finiteXAverage, finiteYAverage, finiteZAverage, uniformConjugationAverage,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  module

theorem sum_list_get {A B : Type*} [AddCommMonoid B] (l : List A) (F : A → B) :
    (∑ i : Fin l.length, F (l.get i)) = (l.map F).sum := by
  rw [← List.sum_ofFn]
  have he : List.ofFn (fun i : Fin l.length => F (l.get i)) = l.map F := by
    calc
      _ = (List.ofFn (fun i : Fin l.length => l.get i)).map F := List.map_ofFn.symm
      _ = _ := by rw [List.ofFn_get]
  rw [he]

theorem finite_tuple_sum (U : Generator → UnitaryMatrix d) :
    (∑ i, symmetricUnitaryOperator (finiteSpectralTuple U i)) =
      (125 : ℂ) • (finiteXAverage U + finiteYAverage U + finiteZAverage U) :=
  (sum_list_get averagingWords (fun w => symmetricUnitaryOperator (eval U w))).trans
    (finite_word_list_sum U)

/-- Express the finite Markov defect on matrix Hilbert space as the
Laplacian of the three subgroup averages. -/
theorem finiteMarkovDefect_hilbert (U : Generator → UnitaryMatrix d) (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (finiteMarkovDefect U X) =
      threeAverageLaplacian (finiteXAverage U) (finiteYAverage U) (finiteZAverage U)
        (finiteMatrixHilbertEquiv d X) := by
  have hsum := congrArg (fun T : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d =>
    T (finiteMatrixHilbertEquiv d X)) (finite_tuple_sum U)
  simp only [sum_apply, smul_apply, add_apply, symmetricUnitaryOperator, halfSum,
    conjugationOperator_apply, ← Finset.smul_sum] at hsum
  change finiteMatrixHilbertEquiv d (X - matrixLazyMarkov (finiteSpectralTuple U) X) = _
  rw [map_sub, matrixLazyMarkov_apply]
  simp only [map_add, map_smul, map_sum]
  simp only [threeAverageLaplacian, smul_apply, add_apply, sub_apply, one_apply_eq_self]
  have hm : lazyMarkovWeight averagingWords.length = (1 / 1500 : ℝ) := by
    rw [averagingWords_length]
    norm_num [lazyMarkovWeight]
  rw [hm]
  have he := congrArg (fun ξ : FiniteMatrixHilbert d => (1 / 750 : ℂ) • ξ) hsum
  simp only [smul_smul] at he
  norm_num at he ⊢
  rw [he]
  simp only [← Complex.coe_smul]
  module

end PolyCounterexample.Spectral
