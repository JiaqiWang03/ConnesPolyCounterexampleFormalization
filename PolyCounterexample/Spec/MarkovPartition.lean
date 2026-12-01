module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Field

@[expose] public noncomputable section
namespace PolyCounterexample

open scoped BigOperators ComplexConjugate

/-- A finite probability space with strictly positive atom weights. -/
structure FiniteProbability (n : ℕ) where
  mass : Fin n → ℝ
  mass_pos : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1

namespace FiniteProbability

variable {n : ℕ} (μ : FiniteProbability n)

/-- The squared weighted `L²` norm of a function. -/
def normSq (f : Fin n → ℂ) : ℝ := ∑ i, μ.mass i * ‖f i‖^2

/-- The weighted `L²` norm of a function. -/
def norm (f : Fin n → ℂ) : ℝ := Real.sqrt (μ.normSq f)

/-- The weighted `L²` pairing, conjugate-linear in its first argument. -/
def pairing (f g : Fin n → ℂ) : ℂ := ∑ i, (μ.mass i : ℂ) * conj (f i) * g i

/-- Integrate a complex function against the finite probability measure. -/
def integral (f : Fin n → ℂ) : ℂ := ∑ i, (μ.mass i : ℂ) * f i

/-- The total probability mass of a finite set of atoms. -/
def setMass (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, μ.mass i

/-- The equivalence class of an atom as a finite set. -/
def partitionClass (s : Setoid (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (s.r i)

/-- Conditional expectation onto functions constant on equivalence classes. -/
def partitionAverage (s : Setoid (Fin n)) (f : Fin n → ℂ) (i : Fin n) : ℂ := by
  classical
  exact (μ.setMass (partitionClass s i) : ℂ)⁻¹ *
    ∑ j ∈ partitionClass s i, (μ.mass j : ℂ) * f j

end FiniteProbability

/-- Reversibility is exactly self-adjointness for the weighted L2 pairing. -/
structure FiniteReversibleMarkov {n : ℕ} (μ : FiniteProbability n) where
  kernel : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ kernel i j
  row_sum : ∀ i, ∑ j, kernel i j = 1
  balance : ∀ i j, μ.mass i * kernel i j = μ.mass j * kernel j i

namespace FiniteReversibleMarkov

variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Apply the Markov kernel to a complex-valued function. -/
def action : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := ∑ j, (P.kernel i j : ℂ) * f j
  map_add' f g := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Positivity of the quadratic form associated with the Markov action. -/
def positive : Prop := ∀ f, 0 ≤ (μ.pairing f (P.action f)).re

/-- The stationary weight of a directed edge. -/
def edgeWeight (i j : Fin n) : ℝ := μ.mass i * P.kernel i j

/-- The total stationary weight crossing out of a set. -/
def boundary (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, P.edgeWeight i j

/-- The Dirichlet energy of a function for the reversible Markov kernel. -/
def energy (f : Fin n → ℂ) : ℝ := (∑ i, ∑ j, P.edgeWeight i j * ‖f i - f j‖^2) / 2

end FiniteReversibleMarkov

/-- Lemma 4.1, with arbitrary positive real atom weights and its exact tolerance. -/
def MarkovPartitionEstimate : Prop :=
  ∀ (n : ℕ) (μ : FiniteProbability n) (P : FiniteReversibleMarkov μ), P.positive →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
      (∀ f : Fin n → ℂ, (∀ i, ‖f i‖ ≤ 1) →
        μ.norm (P.action (P.action f) - P.action f) ≤ ζ^12 / 2^42) →
      ∃ s : Setoid (Fin n), ∀ f : Fin n → ℂ, (∀ i, ‖f i‖ ≤ 1) →
        μ.norm (P.action f - μ.partitionAverage s f) ≤ ζ

end PolyCounterexample
