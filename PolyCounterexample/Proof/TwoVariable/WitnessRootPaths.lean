module

public import PolyCounterexample.Proof.TwoVariable.WitnessPaths
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Computes a two-step root path in the witness matrix. -/
theorem witness_root_two_step (ds : Symbol → A) (a : ℕ) (j : Fin 12) :
    (witnessYUnscaled ds*((4:ℚ) • (witnessX (A := A)))^a*witnessYUnscaled ds) 0 j =
      algebraMap ℚ A ((1:ℚ)^a)*witnessYUnscaled ds 1 j+
      algebraMap ℚ A ((2:ℚ)^a)*witnessYUnscaled ds 2 j+
      algebraMap ℚ A ((3:ℚ)^a)*witnessYUnscaled ds 3 j := by
  rw [witness_scaled_power,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,witnessY_root_row]
  norm_num [Fin.sum_univ_succ,blockEigenvalue]
  norm_num [← map_mul,map_ofNat]
  have h1 : (4:A)*algebraMap ℚ A (1/4) = 1 := by
    have h := congrArg (algebraMap ℚ A) (show (4:ℚ)*(1/4) = 1 by norm_num)
    simpa only [map_mul,map_one,map_ofNat] using h
  have h2 : (4:A)*algebraMap ℚ A (1/2) = 2 := by
    have h := congrArg (algebraMap ℚ A) (show (4:ℚ)*(1/2) = 2 by norm_num)
    simpa only [map_mul,map_ofNat] using h
  have h3 : (4:A)*algebraMap ℚ A (3/4) = 3 := by
    have h := congrArg (algebraMap ℚ A) (show (4:ℚ)*(3/4) = 3 by norm_num)
    simpa only [map_mul,map_ofNat] using h
  rw [h1,h2,h3]
  simp only [one_pow,one_mul]
  abel

/-- Computes an arbitrary root-to-vertex path in the witness matrix. -/
theorem witness_root_path (ds : Symbol → A) (i : Fin 8) (j : Fin 12) :
    (evalPair witnessX (witnessY ds) (path i)) 0 j =
      if hj : 4 ≤ j.val then algebraMap ℚ A (interpolationMatrix i ⟨j.val-4,by omega⟩) else 0 := by
  rw [path,witness_pathTwo,witness_scaled_power (A := A) (exponents i).2,Matrix.mul_diagonal,Matrix.sub_apply,witness_root_two_step]
  have h1 := witnessY_vertex_row ds 0 j
  have h2 := witnessY_vertex_row ds 1 j
  have h3 := witnessY_vertex_row ds 2 j
  change witnessYUnscaled ds 1 j = _ at h1
  change witnessYUnscaled ds 2 j = _ at h2
  change witnessYUnscaled ds 3 j = _ at h3
  rw [h1,h2,h3]
  fin_cases i <;> fin_cases j <;>
    norm_num [exponents,interpolationMatrix,leaves,leafParent,blockEigenvalue,Matrix.smul_apply,
      Matrix.one_apply,Algebra.smul_def,map_ofNat]

end PolyCounterexample.TwoVariable
