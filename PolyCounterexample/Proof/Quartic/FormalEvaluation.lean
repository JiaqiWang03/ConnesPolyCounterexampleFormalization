module

public import PolyCounterexample.Proof.Quartic.Coordinates
public import PolyCounterexample.Proof.Quartic.FormalExpansion
public import PolyCounterexample.Proof.Quartic.MatrixPositive
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Algebra ℤ A]

/-- Values assigned to the formal primitive coordinates by an exact dictionary. -/
def formalValues (ds : Symbol → A) (i : Fin 37) : A :=
  if h : i.val < 15 then ds ⟨i.val,by omega⟩
  else if h' : i.val < 30 then star (ds ⟨i.val-15,by omega⟩)
  else ds ⟨i.val-15,by have := i.isLt; omega⟩

theorem formalPrimitiveCoordinates_evaluate (ds : Symbol → A)
    (hs : ∀ j : Symbol, 15 ≤ j.val → star (ds j) = ds j) (i : Fin 37) :
    evalGaussian (primitiveCoordinates ds) (formalPrimitiveCoordinates i) = formalValues ds i := by
  unfold formalPrimitiveCoordinates formalValues
  split
  · exact primitiveCoordinates_dictionary ds _
  · split
    · rw [evalGaussian_star _ (primitiveCoordinates_selfadjoint ds hs),primitiveCoordinates_dictionary]
    · exact primitiveCoordinates_dictionary ds _

theorem formalExpansion_evaluate (xs : Fin 37 → A) (p : FormalPolynomial) :
    evalGaussian xs (formalPrimitiveExpansion p) =
      multiEval (R := ℤ) (fun i => evalGaussian xs (formalPrimitiveCoordinates i)) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    simp only [formalPrimitiveExpansion,multiEval,MonoidAlgebra.lift_single,map_zsmul,
      FreeMonoid.lift_apply,map_list_prod,List.map_map,Function.comp_def]
    simp only [Algebra.smul_def,zsmul_eq_mul]
    rw [show algebraMap ℤ A c = (c:A) from (map_intCast (algebraMap ℤ A) c)]

theorem formalFFlat_evaluate (ds : Symbol → A)
    (hs : ∀ j : Symbol, 15 ≤ j.val → star (ds j) = ds j) :
    multiEval (R := ℤ) (formalValues ds) formalFFlat = evalGaussian (primitiveCoordinates ds) fFlat := by
  rw [← formal_expansion_fFlat,formalExpansion_evaluate]
  have he : formalValues ds = fun i => evalGaussian (primitiveCoordinates ds) (formalPrimitiveCoordinates i) :=
    funext (fun i => (formalPrimitiveCoordinates_evaluate ds hs i).symm)
  rw [he]

/-- Every exact selfadjoint matrix dictionary gives the formal flat polynomial trace at least `3/4`. -/
theorem formalFFlat_matrix_positive {d : ℕ} [NeZero d] (ds : Symbol → ThomGame.Analysis.CMatrix d)
    (hs : ∀ j : Symbol, 15 ≤ j.val → star (ds j) = ds j) :
    (3/4:ℝ) ≤ (ThomGame.Analysis.normalizedTrace (multiEval (R := ℤ) (formalValues ds) formalFFlat)).re := by
  rw [formalFFlat_evaluate ds hs]
  exact (quartic_matrix_positive d (primitiveCoordinates ds) (primitiveCoordinates_selfadjoint ds hs)).2.1

end PolyCounterexample.Quartic
