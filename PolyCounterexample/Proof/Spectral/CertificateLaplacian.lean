module

public import PolyCounterexample.Proof.Spectral.CertificateGram
public import PolyCounterexample.Proof.Spectral.ResidualCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open Certificate.IntegerData IntegerRelations ThomGame.Word
open scoped BigOperators

/-- The basis index of the positive letter for generator `s`. -/
def positiveIndex (s : Fin 6) : Fin 121 := ⟨2 * s.val + 1, by omega⟩

/-- The basis index of the negative letter for generator `s`. -/
def negativeIndex (s : Fin 6) : Fin 121 := ⟨2 * s.val + 2, by omega⟩

theorem basis_zero : basis.get 0 = [] := by decide

theorem basis_positive (s : Fin 6) : basis.get (positiveIndex s).val = [(s, true)] := by
  have h : ∀ s : Fin 6, basis.get (positiveIndex s).val = [(s, true)] := by decide
  exact h s

theorem basis_negative (s : Fin 6) : basis.get (negativeIndex s).val = [(s, false)] := by
  have h : ∀ s : Fin 6, basis.get (negativeIndex s).val = [(s, false)] := by decide
  exact h s

/-- Coefficients of the difference between a positive generator basis word
and the empty word. -/
def energyCoefficient (s : Fin 6) (i : Fin 121) : ℤ :=
  (if i = positiveIndex s then 1 else 0) - (if i = 0 then 1 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem delta_decomposition (i : Fin 121) :
    deltaCoefficient i.val = (if i = 0 then 12 else 0) -
      ∑ s : Fin 6, ((if i = positiveIndex s then 1 else 0) +
        (if i = negativeIndex s then 1 else 0)) := by
  have h : ∀ i : Fin 121, deltaCoefficient i.val = (if i = 0 then 12 else 0) -
      ∑ s : Fin 6, ((if i = positiveIndex s then 1 else 0) +
        (if i = negativeIndex s then 1 else 0)) := by decide
  exact h i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem laplacian_decomposition (i j : Fin 121) :
    laplacianGram i.val j.val =
      ∑ s : Fin 6, energyCoefficient s i * energyCoefficient s j := by
  have h : ∀ i j : Fin 121, laplacianGram i.val j.val =
      ∑ s : Fin 6, energyCoefficient s i * energyCoefficient s j := by decide
  exact h i j

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluate a certificate basis word on a Hilbert-space vector. -/
def basisVector (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (i : Fin 121) : H :=
  eval U (basis.get i.val) y

@[simp] theorem basisVector_zero (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    basisVector U y 0 = y := by simp [basisVector, basis_zero]

@[simp] theorem basisVector_positive (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (s : Fin 6) :
    basisVector U y (positiveIndex s) = U s y := by
  simp [basisVector, basis_positive, eval, FreeGroup.lift_mk]

@[simp] theorem basisVector_negative (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (s : Fin 6) :
    basisVector U y (negativeIndex s) = (U s)⁻¹ y := by
  simp [basisVector, basis_negative, eval, FreeGroup.lift_mk]

/-- The integer-coefficient Laplacian applied to a vector. -/
def integerLaplacian (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) : H :=
  (12 : ℂ) • y - ∑ s, (U s y + (U s)⁻¹ y)

theorem delta_combination (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    (∑ i : Fin 121, (deltaCoefficient i.val : ℂ) • basisVector U y i) =
      integerLaplacian U y := by
  simp_rw [delta_decomposition, Int.cast_sub, Int.cast_sum, Int.cast_add,
    Int.cast_ite, Int.cast_ofNat, Int.cast_zero, Int.cast_one, sub_smul,
    Finset.sum_smul, add_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp [ite_smul, integerLaplacian, Finset.sum_add_distrib]

theorem energy_combination (s : Fin 6) (v : Fin 121 → H) :
    (∑ i, (energyCoefficient s i : ℂ) • v i) = v (positiveIndex s) - v 0 := by
  simp [energyCoefficient, sub_smul, ite_smul, Finset.sum_sub_distrib]

/-- Evaluate the certificate Laplacian Gram form as the generator energy. -/
theorem laplacian_quadratic (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    (∑ i, ∑ j, (laplacianGram i.val j.val : ℝ) *
      (inner ℂ (basisVector U y i) (basisVector U y j)).re) = generatorEnergy U y := by
  simp_rw [laplacian_decomposition, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  -- Collect the outer sum over the six generator differences.
  have he (s : Fin 6) :
      (∑ i, ∑ j, ((energyCoefficient s i : ℝ) * (energyCoefficient s j : ℝ)) *
        (inner ℂ (basisVector U y i) (basisVector U y j)).re) = ‖U s y - y‖ ^ 2 := by
    rw [← real_combination_norm_sq]
    simp only [Complex.ofReal_intCast]
    rw [energy_combination, basisVector_positive, basisVector_zero]
  calc
    _ = ∑ i : Fin 121, ∑ s : Fin 6, ∑ j : Fin 121,
        ((energyCoefficient s i : ℝ) * (energyCoefficient s j : ℝ)) *
          (inner ℂ (basisVector U y i) (basisVector U y j)).re := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ s : Fin 6, ∑ i : Fin 121, ∑ j : Fin 121,
        ((energyCoefficient s i : ℝ) * (energyCoefficient s j : ℝ)) *
          (inner ℂ (basisVector U y i) (basisVector U y j)).re := Finset.sum_comm
    _ = _ := by simp only [he, generatorEnergy]

end PolyCounterexample.Spectral
