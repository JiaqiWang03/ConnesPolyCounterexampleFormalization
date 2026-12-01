module

public import PolyCounterexample.Spec.Polynomial
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- Complex `d × d` matrices equipped with their C*-algebra structure. -/
abbrev Mat (d : ℕ) := CStarMatrix (Fin d) (Fin d) ℂ

/-- Evaluate a noncommutative integer polynomial at a six-element tuple. -/
def eval {A : Type*} [Ring A] (xs : Fin 6 → A) : NCPolynomial ℤ →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A Word (FreeMonoid.lift xs)

/-- The normalized matrix trace. -/
def normalizedTrace {d : ℕ} (a : Mat d) : ℂ :=
  (d : ℂ)⁻¹ * Matrix.trace (CStarMatrix.ofMatrix.symm a)

/-- The matrix-valued sum of the fifteen relation penalties. -/
def penaltyPart {d : ℕ} (xs : Fin 6 → Mat d) : Mat d :=
  (penaltyWords.map (fun w =>
    2 - FreeMonoid.lift xs w - star (FreeMonoid.lift xs w))).sum

/-- The real normalized trace of the relation-penalty sum. -/
def totalPenalty {d : ℕ} (xs : Fin 6 → Mat d) : ℝ :=
  (normalizedTrace (penaltyPart xs)).re

/-- The matrix-positivity assertion of Theorem 5.10, for exactly the specified polynomial. -/
def MatrixPositive : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ xs : Fin 6 → Mat d,
    (∀ i, IsSelfAdjoint (xs i)) → (∀ i, ‖xs i‖ ≤ 1) →
    (3 / 4 : ℝ) ≤ (normalizedTrace (eval xs f)).re

end PolyCounterexample
