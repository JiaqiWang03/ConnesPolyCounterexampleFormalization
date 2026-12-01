module

public import PolyCounterexample.Spec.IntegerRelations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open IntegerRelations ThomGame.Word
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The total squared displacement of a vector under six isometries. -/
def generatorEnergy (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) : ℝ :=
  ∑ i, ‖U i y - y‖ ^ 2

theorem generatorEnergy_nonneg (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    0 ≤ generatorEnergy U y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem generator_displacement_le (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (i : Fin 6) :
    ‖U i y - y‖ ≤ Real.sqrt (generatorEnergy U y) :=
  (Real.le_sqrt (norm_nonneg _) (generatorEnergy_nonneg U y)).mpr
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖U j y - y‖) (Finset.mem_univ i))

theorem inverse_displacement (U : H ≃ₗᵢ[ℂ] H) (y : H) :
    ‖U⁻¹ y - y‖ = ‖U y - y‖ := by
  calc
    ‖U⁻¹ y - y‖ = ‖U (U⁻¹ y - y)‖ := (U.norm_map _).symm
    _ = ‖y - U y‖ := by rw [map_sub]; simp
    _ = ‖U y - y‖ := norm_sub_rev _ _

theorem product_displacement (U V : H ≃ₗᵢ[ℂ] H) (y : H) :
    ‖(U * V) y - y‖ ≤ ‖U y - y‖ + ‖V y - y‖ := by
  change ‖U (V y) - y‖ ≤ _
  calc
    ‖U (V y) - y‖ ≤ ‖U (V y) - U y‖ + ‖U y - y‖ := by
      simpa only [dist_eq_norm] using dist_triangle (U (V y)) (U y) y
    _ = ‖U y - y‖ + ‖V y - y‖ := by rw [← map_sub, U.norm_map, add_comm]

/-- Bound the displacement along a signed word by its length times the
square root of the generator energy. -/
theorem word_displacement_le (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (w : SignedWord) :
    ‖eval U w y - y‖ ≤ (w.length : ℝ) * Real.sqrt (generatorEnergy U y) := by
  induction w with
  | nil => simp
  | cons letter w ih =>
    obtain ⟨i, sign⟩ := letter
    have hs : ‖eval U [(i, sign)] y - y‖ ≤ Real.sqrt (generatorEnergy U y) := by
      cases sign
      · have hi := generator_displacement_le U y i
        rw [← inverse_displacement (U i) y] at hi
        simpa [eval, FreeGroup.lift_mk] using hi
      · simpa [eval, FreeGroup.lift_mk] using generator_displacement_le U y i
    have he : eval U ((i, sign) :: w) = eval U [(i, sign)] * eval U w :=
      eval_append U [(i, sign)] w
    rw [he]
    calc
      _ ≤ ‖eval U [(i, sign)] y - y‖ + ‖eval U w y - y‖ := product_displacement _ _ _
      _ ≤ Real.sqrt (generatorEnergy U y) + (w.length : ℝ) * Real.sqrt (generatorEnergy U y) :=
        add_le_add hs ih
      _ = ((List.length ((i, sign) :: w) : ℕ) : ℝ) * Real.sqrt (generatorEnergy U y) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

theorem word_energy_le (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (w : SignedWord) :
    ‖eval U w y - y‖ ^ 2 ≤ (w.length : ℝ) ^ 2 * generatorEnergy U y := by
  have hn := word_displacement_le U y w
  have hnonneg : 0 ≤ (w.length : ℝ) * Real.sqrt (generatorEnergy U y) := by positivity
  have hsq := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hn
  simpa only [mul_pow, Real.sq_sqrt (generatorEnergy_nonneg U y)] using hsq

end PolyCounterexample.Spectral
