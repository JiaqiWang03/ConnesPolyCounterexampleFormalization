module

public import PolyCounterexample.Proof.TwoVariable.WitnessReadouts
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Multiplication by a matrix with root-column support selects the corresponding entry. -/
theorem rootColumn_multiply (M N : Matrix (Fin 12) (Fin 12) A) (i j : Fin 12) :
    (M*(rootCorner (A := A))*N) i j = M i 0*N 0 j := by
  rw [Matrix.mul_apply]
  simp only [rootCorner_right]
  simp [ite_mul]

/-- The root corner projection is idempotent. -/
theorem rootCorner_idempotent : (rootCorner (A := A))*(rootCorner (A := A)) = rootCorner := by
  rw [rootCorner,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split_ifs <;> simp

/-- Right multiplication by a root product isolates its final root factor. -/
theorem rootProduct_right (bs : Fin 37 → Matrix (Fin 12) (Fin 12) A)
    (w : List (Fin 37)) (hw : w ≠ []) :
    (w.map (fun i => bs i*(rootCorner (A := A)))).prod*(rootCorner (A := A)) = (w.map (fun i => bs i*(rootCorner (A := A)))).prod := by
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons i w ih =>
    cases w with
    | nil => simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,rootCorner_idempotent]
    | cons j w =>
      have hi := ih (by simp)
      simp only [List.map_cons,List.prod_cons] at hi ⊢
      rw [mul_assoc,hi]

/-- Evaluates a root product at the root vertex. -/
theorem rootProduct_root (bs : Fin 37 → Matrix (Fin 12) (Fin 12) A) (w : List (Fin 37)) :
    ((w.map (fun i => bs i*(rootCorner (A := A)))).prod) 0 0 = (w.map (fun i => bs i 0 0)).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [rootColumn_multiply,ih]

/-- Right multiplication by the root corner reduces matrix trace to the root entry. -/
theorem matrixTrace_rightCorner (M : Matrix (Fin 12) (Fin 12) A) : Matrix.trace (M*(rootCorner (A := A))) = M 0 0 := by
  simp only [Matrix.trace,Matrix.diag,rootCorner_right]
  simp

/-- Computes the witness trace of an encoded word through its root entry. -/
theorem witness_encodeWord_trace (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (w : MultiWord 37) :
    Matrix.trace (evalPair witnessX (witnessY ds) (encodeWord w)) = FreeMonoid.lift (formalValues ds) w := by
  unfold encodeWord
  split
  · have hw : w.toList = [] := List.isEmpty_iff.mp ‹_›
    rw [witnessX_corner,FreeMonoid.lift_apply,hw]
    simp [rootCorner,Matrix.trace_diagonal]
  · have hn : ¬w.toList.isEmpty = true := by assumption
    have hw : w.toList ≠ [] := fun he => hn (by simp [he])
    simp only [FreeMonoid.lift_apply,map_list_prod,List.map_map,Function.comp_def,map_mul,witnessX_corner]
    rw [← rootProduct_right (fun i => evalPair witnessX (witnessY ds) (formalReadout i)) w.toList hw,
      matrixTrace_rightCorner (A := A),rootProduct_root (A := A)]
    simp only [witness_formal_root ds hs]

variable [Algebra ℤ A]

/-- Computes the witness trace of an encoded formal polynomial. -/
theorem witness_encode_trace (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (p : FormalPolynomial) :
    Matrix.trace (evalPair witnessX (witnessY ds) (encode p)) = multiEval (R := ℤ) (formalValues ds) p := by
  classical
  change Matrix.trace (evalPair witnessX (witnessY ds) (∑ w ∈ p.coeff.support, (p.coeff w:ℚ) • encodeWord w)) = _
  simp only [map_sum,map_smul,Matrix.trace_sum,Matrix.trace_smul,witness_encodeWord_trace ds hs,
    multiEval,MonoidAlgebra.lift_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [Int.cast_smul_eq_zsmul ℚ,Algebra.smul_def,zsmul_eq_mul]
  rw [show algebraMap ℤ A (p.coeff w) = (p.coeff w:A) from map_intCast (algebraMap ℤ A) (p.coeff w)]

end PolyCounterexample.TwoVariable
