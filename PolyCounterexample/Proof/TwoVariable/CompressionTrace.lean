module

public import PolyCounterexample.Proof.TwoVariable.CompressionWords
public import PolyCounterexample.Proof.TwoVariable.Readouts
public import PolyCounterexample.Proof.Quartic.FormalEvaluation
public import ThomGame.Analysis.MatrixProjectionExclusion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis Matrix Quartic
variable {d r : ℕ}
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- The matrix trace commutes with rational scalar multiplication. -/
@[simp] theorem trace_rat_smul (c : ℚ) (A : CMatrix d) : τ (c • A) = (c:ℂ)*τ A := by
  rw [← Rat.cast_smul_eq_qsmul ℂ,ThomGame.Analysis.normalizedTrace_smul]

/-- The matrix trace commutes with integer scalar multiplication. -/
@[simp] theorem trace_int_smul (c : ℤ) (A : CMatrix d) : τ (c • A) = (c:ℂ)*τ A := by
  rw [← Int.cast_smul_eq_zsmul ℂ,ThomGame.Analysis.normalizedTrace_smul]

/-- Pair evaluation commutes with the star operation at selfadjoint inputs. -/
theorem evalPair_star (A B : CMatrix d) (hA : star A = A) (hB : star B = B) (p : Polynomial2) :
    evalPair A B (star p) = star (evalPair A B p) :=
  ratEval_star ![A,B] (by intro i; fin_cases i <;> assumption) p

/-- Compresses the operator dictionary through a rectangular frame. -/
def compressedSymbols (A B : CMatrix d) (F : Matrix (Fin d) (Fin r) ℂ) (u : Symbol) : CMatrix r :=
  Fᴴ*evalPair A B (symbolReadout u)*F

/-- The compressed dictionary remains selfadjoint at the designated symbols. -/
theorem compressedSymbols_selfadjoint (A B : CMatrix d) (F : Matrix (Fin d) (Fin r) ℂ)
    (hA : star A = A) (hB : star B = B) (u : Symbol) (hu : 15 ≤ u.val) :
    star (compressedSymbols A B F u) = compressedSymbols A B F u := by
  have he : star (evalPair A B (symbolReadout u)) = evalPair A B (symbolReadout u) := by
    rw [← evalPair_star A B hA hB,symbolReadout_selfadjoint u hu]
  simp only [compressedSymbols,star_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] at he ⊢
  rw [he]

/-- Frame compression identifies each compressed formal readout with its symbol value. -/
theorem compressedFormalReadout (A B : CMatrix d) (F : Matrix (Fin d) (Fin r) ℂ)
    (hA : star A = A) (hB : star B = B) (i : Fin 37) :
    Fᴴ*evalPair A B (formalReadout i)*F = formalValues (compressedSymbols A B F) i := by
  unfold formalReadout formalValues
  split
  · rfl
  · split
    · rw [evalPair_star A B hA hB]
      simp only [compressedSymbols,star_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    · rfl

/-- Computes the frame trace of an encoded formal polynomial. -/
theorem encode_trace_frame [NeZero d] [NeZero r]
    (A B : CMatrix d) (F : Matrix (Fin d) (Fin r) ℂ) (hF : Fᴴ*F = 1)
    (hP : evalPair A B corner = F*Fᴴ) (hA : star A = A) (hB : star B = B) (p : FormalPolynomial) :
    τ (evalPair A B (encode p)) = (r:ℂ)/d *
      τ (multiEval (R := ℤ) (formalValues (compressedSymbols A B F)) p) := by
  classical
  change τ (evalPair A B (∑ w ∈ p.coeff.support, (p.coeff w:ℚ) • encodeWord w)) = _
  simp only [map_sum,map_smul,ThomGame.Analysis.normalizedTrace_sum,trace_rat_smul]
  simp only [multiEval,MonoidAlgebra.lift_apply,Finsupp.sum,ThomGame.Analysis.normalizedTrace_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have he := encodeWord_trace_frame A B F hF hP w
  have hv : (fun i => Fᴴ*evalPair A B (formalReadout i)*F) = formalValues (compressedSymbols A B F) :=
    funext (compressedFormalReadout A B F hA hB)
  rw [hv] at he
  rw [he]
  have hz : τ ((p.coeff w) • FreeMonoid.lift (formalValues (compressedSymbols A B F)) w) =
      (p.coeff w:ℂ)*τ (FreeMonoid.lift (formalValues (compressedSymbols A B F)) w) := by
    norm_cast
    exact trace_int_smul _ _
  rw [hz]
  norm_cast
  ring

/-- The matrix trace of the encoded polynomial `G` is real at selfadjoint inputs. -/
theorem G_trace_real (A B : CMatrix d) (hA : star A = A) (hB : star B = B) :
    (τ (evalPair A B G)).re = (τ (evalPair A B (encode formalFFlat))).re := by
  simp only [G,map_smul,map_add,trace_rat_smul,ThomGame.Analysis.normalizedTrace_add,
    evalPair_star A B hA hB,ThomGame.Analysis.normalizedTrace_star]
  simp only [Complex.mul_re,Complex.add_re,Complex.star_def,Complex.conj_re,Complex.add_im,
    Complex.conj_im]
  norm_num
  ring

end PolyCounterexample.TwoVariable
