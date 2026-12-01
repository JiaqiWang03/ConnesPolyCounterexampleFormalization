module

public import PolyCounterexample.Spec.TwoVariableWitness
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Algebra ℚ A]
  [StarModule ℂ A]

/-- Star subalgebras over the complex numbers are closed under rational scalar multiplication. -/
theorem rational_smul_mem (S : StarSubalgebra ℂ A) (q : ℚ) {a : A} (ha : a ∈ S) : q • a ∈ S := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact S.smul_mem ha _

/-- Rational scalars embedded in the algebra belong to every complex star subalgebra. -/
theorem rational_algebraMap_mem (S : StarSubalgebra ℂ A) (q : ℚ) : algebraMap ℚ A q ∈ S := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact rational_smul_mem S q S.one_mem

/-- Matrix multiplication preserves entrywise membership in a star subalgebra. -/
theorem matrix_mul_entries_mem {m n k : Type*} [Fintype n]
    (S : StarSubalgebra ℂ A) (M : Matrix m n A) (N : Matrix n k A)
    (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) (i : m) (j : k) : (M*N) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem (fun l _ => S.mul_mem (hM i l) (hN l j))

/-- Every witness-payload entry belongs to a star subalgebra containing the dictionary. -/
theorem witnessPayload_mem (S : StarSubalgebra ℂ A) (ds : Symbol → A)
    (hd : ∀ u, ds u ∈ S) (i j : Fin 8) : witnessPayload ds i j ∈ S := by
  fin_cases i <;> fin_cases j <;> simp only [witnessPayload,Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact hd _ | exact star_mem (hd _) | exact S.zero_mem |
      exact rational_smul_mem S (1/2:ℚ) (hd 21)

/-- Every witness-leaf-block entry belongs to a star subalgebra containing the dictionary. -/
theorem witnessLeafBlock_mem (S : StarSubalgebra ℂ A) (ds : Symbol → A)
    (hd : ∀ u, ds u ∈ S) (i j : Fin 8) : witnessLeafBlock ds i j ∈ S :=
  matrix_mul_entries_mem S _ _
    (matrix_mul_entries_mem S inverseOver (witnessPayload ds)
      (fun _ _ => rational_algebraMap_mem S _) (witnessPayload_mem S ds hd))
    (fun _ _ => rational_algebraMap_mem S _) i j

/-- Every entry of the first witness belongs to every complex star subalgebra. -/
theorem witnessX_mem (S : StarSubalgebra ℂ A) (i j : Fin 12) : (witnessX (A := A)) i j ∈ S := by
  unfold witnessX
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact rational_algebraMap_mem S _
  · exact S.zero_mem

/-- Every entry of the second witness belongs to a star subalgebra containing the dictionary. -/
theorem witnessY_mem (S : StarSubalgebra ℂ A) (ds : Symbol → A)
    (hd : ∀ u, ds u ∈ S) (i j : Fin 12) : witnessY ds i j ∈ S := by
  refine rational_smul_mem S _ (S.add_mem (rational_algebraMap_mem S _) ?_)
  split_ifs
  · exact witnessLeafBlock_mem S ds hd _ _
  · exact S.zero_mem
  · exact S.zero_mem

end PolyCounterexample.TwoVariable
