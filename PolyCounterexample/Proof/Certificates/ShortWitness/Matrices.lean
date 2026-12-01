module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Basic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint

/-- A row-major list of the nine entries of a `3 × 3` integer matrix. -/
abbrev RawMatrix := List ℤ

def rawIdentity : RawMatrix := [1, 0, 0, 0, 1, 0, 0, 0, 1]

def rawMatrixMul (a b : RawMatrix) : RawMatrix :=
  [a.getD 0 0 * b.getD 0 0 + a.getD 1 0 * b.getD 3 0 + a.getD 2 0 * b.getD 6 0,
   a.getD 0 0 * b.getD 1 0 + a.getD 1 0 * b.getD 4 0 + a.getD 2 0 * b.getD 7 0,
   a.getD 0 0 * b.getD 2 0 + a.getD 1 0 * b.getD 5 0 + a.getD 2 0 * b.getD 8 0,
   a.getD 3 0 * b.getD 0 0 + a.getD 4 0 * b.getD 3 0 + a.getD 5 0 * b.getD 6 0,
   a.getD 3 0 * b.getD 1 0 + a.getD 4 0 * b.getD 4 0 + a.getD 5 0 * b.getD 7 0,
   a.getD 3 0 * b.getD 2 0 + a.getD 4 0 * b.getD 5 0 + a.getD 5 0 * b.getD 8 0,
   a.getD 6 0 * b.getD 0 0 + a.getD 7 0 * b.getD 3 0 + a.getD 8 0 * b.getD 6 0,
   a.getD 6 0 * b.getD 1 0 + a.getD 7 0 * b.getD 4 0 + a.getD 8 0 * b.getD 7 0,
   a.getD 6 0 * b.getD 2 0 + a.getD 7 0 * b.getD 5 0 + a.getD 8 0 * b.getD 8 0]

def rawOffDiagonal (i : Fin 6) : ℕ := [1, 2, 3, 5, 6, 7].getD i.val 0

def rawSignedMatrix (i : Fin 6) (b : Bool) : RawMatrix :=
  rawIdentity.set (rawOffDiagonal i) (if b then 1 else -1)

/-- Evaluate a raw word as a row-major integer matrix using elementary generator matrices. -/
def rawMatrixWord : RawWord → RawMatrix
  | [] => rawIdentity
  | s :: w => rawMatrixMul (rawSignedMatrix (RawWord.letter s).1 (RawWord.letter s).2)
      (rawMatrixWord w)

theorem matrixCode_injective : Function.Injective matrixCode := by
  intro g h hgh
  apply Subtype.ext
  ext i j
  simp only [matrixCode, List.cons.injEq] at hgh
  fin_cases i <;> fin_cases j <;> simp_all

theorem matrixCode_mul (g h : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    matrixCode (g * h) = rawMatrixMul (matrixCode g) (matrixCode h) := by
  simp [matrixCode, rawMatrixMul, Matrix.mul_apply, Fin.sum_univ_three, List.getD]

theorem rawSignedMatrix_eq (i : Fin 6) (b : Bool) :
    rawSignedMatrix i b = matrixCode (certificateImage (FreeGroup.mk [(i, b)])) := by
  fin_cases i <;> cases b <;>
    norm_num [rawSignedMatrix, rawOffDiagonal, rawIdentity, matrixCode, certificateImage,
      FreeGroup.lift_mk, Matrix.SpecialLinearGroup.transvection_inv,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection, Pi.single_apply]

/-- Raw matrix evaluation agrees with the certificate representation on group words. -/
theorem rawMatrixWord_eq (w : RawWord) :
    rawMatrixWord w = matrixCode (certificateImage w.toGroup) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      simp only [rawMatrixWord, RawWord.toGroup, List.map_cons]
      rw [show RawWord.letter s :: w.map RawWord.letter =
        [RawWord.letter s] ++ w.map RawWord.letter from rfl]
      rw [← FreeGroup.mul_mk, map_mul, matrixCode_mul, ← rawSignedMatrix_eq]
      exact congrArg (rawMatrixMul (rawSignedMatrix (RawWord.letter s).1
        (RawWord.letter s).2)) ih

end PolyCounterexample.Blueprint.ShortWitness
