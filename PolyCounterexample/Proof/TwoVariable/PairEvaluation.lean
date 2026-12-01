module

public import PolyCounterexample.Spec.TwoVariableEvaluation
public import PolyCounterexample.Proof.Algebra.RationalEvaluation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]

/-- Pair evaluation of the first coordinate returns the first input. -/
@[simp] theorem pairEval_X (x y : A) : evalPair x y X = x := by simp [evalPair,X]

/-- Pair evaluation of the second coordinate returns the second input. -/
@[simp] theorem pairEval_Y (x y : A) : evalPair x y Y = y := by simp [evalPair,Y]

/-- Pair evaluation of `chi` depends only on the first input. -/
theorem pairEval_chi (x y : A) :
    evalPair x y chi = (4:ℚ) • x*((4:ℚ) • x-1)*((4:ℚ) • x-2)*((4:ℚ) • x-3) := by
  simp only [chi,map_mul,map_sub,map_smul,map_one,map_ofNat,pairEval_X]

/-- Pair evaluation of `corner` depends only on the first input. -/
theorem pairEval_corner (x y : A) :
    evalPair x y corner = (-1/6:ℚ) • (((4:ℚ) • x-1)*((4:ℚ) • x-2)*((4:ℚ) • x-3)) := by
  simp only [corner,map_mul,map_sub,map_smul,map_one,map_ofNat,pairEval_X]

/-- Algebra homomorphisms commute with pair evaluation. -/
theorem pairEval_map (f : A →ₐ[ℚ] B) (x y : A) (p : Polynomial2) :
    f (evalPair x y p) = evalPair (f x) (f y) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    simp only [evalPair,ratEval_single,map_smul,FreeMonoid.lift_apply,map_list_prod,List.map_map]
    have he : (⇑f ∘ ![x,y]) = ![f x,f y] := by
      funext i
      fin_cases i <;> rfl
    rw [he]

/-- Pair evaluation on diagonal matrices is diagonal entrywise. -/
theorem pairEval_diagonal {n : ℕ} (x y : Fin n → A) (p : Polynomial2) :
    evalPair (Matrix.diagonal x) (Matrix.diagonal y) p =
      Matrix.diagonal (fun i => evalPair (x i) (y i) p) := by
  have he := pairEval_map (Matrix.diagonalAlgHom (n := Fin n) (R := ℚ) (α := A)) x y p
  change Matrix.diagonal (evalPair x y p) = evalPair (Matrix.diagonal x) (Matrix.diagonal y) p at he
  rw [← he]
  congr 1
  funext i
  exact pairEval_map (Pi.evalAlgHom ℚ (fun _ : Fin n => A) i) x y p

variable [StarRing A] [StarModule ℚ A]

/-- Pair evaluation commutes with the star operation at selfadjoint inputs. -/
theorem pairEval_star (x y : A) (hx : star x = x) (hy : star y = y) (p : Polynomial2) :
    evalPair x y (star p) = star (evalPair x y p) :=
  ratEval_star ![x,y] (by intro i; fin_cases i <;> assumption) p

end PolyCounterexample.TwoVariable
