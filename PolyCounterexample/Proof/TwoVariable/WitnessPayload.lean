module

public import PolyCounterexample.Spec.TwoVariableWitness
public import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic Matrix
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- Reading the payload symbols recovers the original dictionary. -/
theorem payload_recovers (ds : Symbol → A) : payloadSymbols (witnessPayload ds) = ds := by
  funext i
  fin_cases i <;> try rfl
  change (1/2:ℚ) • ds 21+(1/2:ℚ) • ds 21 = ds 21
  rw [← add_smul]
  norm_num

set_option maxHeartbeats 600000 in
/-- The witness payload is Hermitian when the designated dictionary values are selfadjoint. -/
theorem witnessPayload_hermitian (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) :
    (witnessPayload ds)ᴴ = witnessPayload ds := by
  have h15 := hs 15 (by decide)
  have h16 := hs 16 (by decide)
  have h17 := hs 17 (by decide)
  have h18 := hs 18 (by decide)
  have h19 := hs 19 (by decide)
  have h20 := hs 20 (by decide)
  have h21 := hs 21 (by decide)
  ext i j
  fin_cases i <;> fin_cases j
  · change star (ds 15) = ds 15
    exact h15
  · change star (star (ds 0)) = ds 0
    exact star_star _
  · change star (star (ds 1)) = ds 1
    exact star_star _
  · change star (star (ds 2)) = ds 2
    exact star_star _
  · change star (star (ds 3)) = ds 3
    exact star_star _
  · change star (star (ds 4)) = ds 4
    exact star_star _
  · change star ((1/2:ℚ) • ds 21) = (1/2:ℚ) • ds 21
    rw [star_smul,star_trivial,h21]
  · change star (0) = 0
    exact star_zero _
  · change star (ds 0) = star (ds 0)
    rfl
  · change star (ds 16) = ds 16
    exact h16
  · change star (star (ds 5)) = ds 5
    exact star_star _
  · change star (star (ds 6)) = ds 6
    exact star_star _
  · change star (star (ds 7)) = ds 7
    exact star_star _
  · change star (star (ds 8)) = ds 8
    exact star_star _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (ds 1) = star (ds 1)
    rfl
  · change star (ds 5) = star (ds 5)
    rfl
  · change star (ds 17) = ds 17
    exact h17
  · change star (star (ds 9)) = ds 9
    exact star_star _
  · change star (star (ds 10)) = ds 10
    exact star_star _
  · change star (star (ds 11)) = ds 11
    exact star_star _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (ds 2) = star (ds 2)
    rfl
  · change star (ds 6) = star (ds 6)
    rfl
  · change star (ds 9) = star (ds 9)
    rfl
  · change star (ds 18) = ds 18
    exact h18
  · change star (star (ds 12)) = ds 12
    exact star_star _
  · change star (star (ds 13)) = ds 13
    exact star_star _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (ds 3) = star (ds 3)
    rfl
  · change star (ds 7) = star (ds 7)
    rfl
  · change star (ds 10) = star (ds 10)
    rfl
  · change star (ds 12) = star (ds 12)
    rfl
  · change star (ds 19) = ds 19
    exact h19
  · change star (star (ds 14)) = ds 14
    exact star_star _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (ds 4) = star (ds 4)
    rfl
  · change star (ds 8) = star (ds 8)
    rfl
  · change star (ds 11) = star (ds 11)
    rfl
  · change star (ds 13) = star (ds 13)
    rfl
  · change star (ds 14) = star (ds 14)
    rfl
  · change star (ds 20) = ds 20
    exact h20
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star ((1/2:ℚ) • ds 21) = (1/2:ℚ) • ds 21
    rw [star_smul,star_trivial,h21]
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _
  · change star (0) = 0
    exact star_zero _

/-- The mapped interpolation matrix and inverse multiply to the identity on the right. -/
theorem interpolationOver_inverse : (interpolationOver:Matrix (Fin 8) (Fin 8) A)*inverseOver = 1 := by
  rw [interpolationOver,inverseOver,← Matrix.map_mul]
  rw [interpolation_inverse_right]
  exact Matrix.map_one (algebraMap ℚ A) (map_zero _) (map_one _)

/-- The mapped interpolation matrix and inverse multiply to the identity on the left. -/
theorem inverseOver_interpolation : (inverseOver:Matrix (Fin 8) (Fin 8) A)*interpolationOver = 1 := by
  rw [interpolationOver,inverseOver,← Matrix.map_mul]
  rw [interpolation_inverse_left]
  exact Matrix.map_one (algebraMap ℚ A) (map_zero _) (map_one _)

/-- The transpose of the mapped inverse is a right inverse of the transposed interpolation matrix.
The transpose of the mapped inverse is a right inverse of the transposed interpolation matrix. -/
theorem inverseOver_transpose_right :
    (inverseOver:Matrix (Fin 8) (Fin 8) A)ᵀ*interpolationOverᵀ = 1 := by
  have he : interpolationInverseᵀ*interpolationMatrixᵀ = 1 := by
    rw [← Matrix.transpose_mul,interpolation_inverse_right,Matrix.transpose_one]
  have hm := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M.map (algebraMap ℚ A)) he
  rw [Matrix.map_mul,Matrix.map_one (algebraMap ℚ A) (map_zero _) (map_one _)] at hm
  exact hm

/-- Conjugating the witness leaf block by interpolation recovers the witness payload. -/
theorem witnessLeafBlock_recovers (ds : Symbol → A) :
    interpolationOver*witnessLeafBlock ds*interpolationOverᵀ = witnessPayload ds := by
  calc
    _ = (interpolationOver*inverseOver)*witnessPayload ds*(inverseOverᵀ*interpolationOverᵀ) := by
      simp only [witnessLeafBlock,Matrix.mul_assoc]
    _ = _ := by rw [interpolationOver_inverse,inverseOver_transpose_right,Matrix.one_mul,Matrix.mul_one]

/-- Every mapped interpolation-inverse entry is selfadjoint. -/
theorem inverseOver_star_entry (i j : Fin 8) : star ((inverseOver:Matrix (Fin 8) (Fin 8) A) i j) = inverseOver i j := by
  change star (algebraMap ℚ A (interpolationInverse i j)) = algebraMap ℚ A (interpolationInverse i j)
  have he : algebraMap ℚ A (interpolationInverse i j) = (interpolationInverse i j) • (1:A) := by
    rw [Algebra.smul_def,mul_one]
  rw [he,star_smul,star_trivial,star_one]

/-- The witness leaf block is Hermitian when the designated dictionary values are selfadjoint. -/
theorem witnessLeafBlock_hermitian (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) :
    (witnessLeafBlock ds)ᴴ = witnessLeafBlock ds := by
  have hw : (inverseOver:Matrix (Fin 8) (Fin 8) A)ᴴ = inverseOverᵀ := by
    ext i j
    exact inverseOver_star_entry j i
  have ht : (inverseOverᵀ:Matrix (Fin 8) (Fin 8) A)ᴴ = inverseOver := by
    ext i j
    exact inverseOver_star_entry i j
  simp only [witnessLeafBlock,Matrix.conjTranspose_mul,hw,ht,witnessPayload_hermitian ds hs,Matrix.mul_assoc]

end PolyCounterexample.TwoVariable
