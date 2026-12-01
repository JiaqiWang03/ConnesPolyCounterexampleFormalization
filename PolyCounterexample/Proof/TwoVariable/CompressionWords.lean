module

public import PolyCounterexample.Spec.TwoVariableEvaluation
public import PolyCounterexample.Proof.Algebra.RationalEvaluation
public import ThomGame.Analysis.MatrixFrameCompression
public import ThomGame.Analysis.MatrixReducingFrame
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis Matrix
variable {d r n : ℕ}
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- The alternating word has a final corner factor whenever it is nonempty. -/
theorem alternating_word_right (P : CMatrix d) (hP : P*P = P)
    (bs : Fin n → CMatrix d) (w : List (Fin n)) (hw : w ≠ []) :
    (w.map (fun i => bs i*P)).prod*P = (w.map (fun i => bs i*P)).prod := by
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons i w ih =>
    cases w with
    | nil => simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,hP]
    | cons j w =>
      simp only [List.map_cons,List.prod_cons]
      have hi := ih (by simp)
      simp only [List.map_cons,List.prod_cons] at hi
      rw [mul_assoc,hi]

/-- A frame transports the alternating-word identity to the compressed matrices. -/
theorem frame_alternating_word (F : Matrix (Fin d) (Fin r) ℂ) (hF : Fᴴ*F = 1)
    (bs : Fin n → CMatrix d) (w : List (Fin n)) :
    (F*Fᴴ)*(w.map (fun i => bs i*(F*Fᴴ))).prod =
      matrixFrameLift F ((w.map (fun i => Fᴴ*bs i*F)).prod) := by
  induction w with
  | nil => simp only [List.map_nil,List.prod_nil,mul_one,matrixFrameLift_one]
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    have he : (F*Fᴴ)*(bs i*(F*Fᴴ)*(w.map (fun i => bs i*(F*Fᴴ))).prod) =
        (F*Fᴴ)*bs i*((F*Fᴴ)*(w.map (fun i => bs i*(F*Fᴴ))).prod) := by
      simp only [Matrix.mul_assoc]
    rw [he,ih]
    simp only [matrixFrameLift,Matrix.mul_assoc]

/-- Pair evaluation of an encoded word is the corresponding product of formal readouts. -/
theorem evalPair_encodeWord (A B : CMatrix d) (w : MultiWord 37) :
    evalPair A B (encodeWord w) =
      if w.toList.isEmpty then evalPair A B corner
      else (w.toList.map (fun i => evalPair A B (formalReadout i)*evalPair A B corner)).prod := by
  unfold encodeWord
  split
  · simp only [if_pos ‹_›]
  · simp only [if_neg ‹_›,FreeMonoid.lift_apply,map_list_prod,List.map_map,Function.comp_def,map_mul]

/-- Computes the frame trace of an encoded word through its endpoint factors. -/
theorem encodeWord_trace_frame [NeZero d] [NeZero r]
    (A B : CMatrix d) (F : Matrix (Fin d) (Fin r) ℂ) (hF : Fᴴ*F = 1)
    (hP : evalPair A B corner = F*Fᴴ) (w : MultiWord 37) :
    τ (evalPair A B (encodeWord w)) = (r:ℂ)/d *
      τ (FreeMonoid.lift (fun i => Fᴴ*evalPair A B (formalReadout i)*F) w) := by
  rw [evalPair_encodeWord,hP,FreeMonoid.lift_apply]
  split
  · have hw : w.toList = [] := List.isEmpty_iff.mp ‹_›
    rw [hw,List.map_nil,List.prod_nil]
    simpa only [matrixFrameLift_one] using normalizedTrace_frameLift_scale hF (1:CMatrix r)
  · have hempty : ¬w.toList.isEmpty = true := by assumption
    have hw : w.toList ≠ [] := fun he => hempty (by simp [he])
    have hPP : (F*Fᴴ)*(F*Fᴴ) = F*Fᴴ := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ F,hF,Matrix.one_mul]
    have hr := alternating_word_right (F*Fᴴ) hPP (fun i => evalPair A B (formalReadout i)) w.toList hw
    calc
      _ = τ ((F*Fᴴ)*(w.toList.map (fun i => evalPair A B (formalReadout i)*(F*Fᴴ))).prod) := by
        rw [ThomGame.Analysis.normalizedTrace_mul_comm,hr]
      _ = _ := by rw [frame_alternating_word F hF,normalizedTrace_frameLift_scale hF]

end PolyCounterexample.TwoVariable
