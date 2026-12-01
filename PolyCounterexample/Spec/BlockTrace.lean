module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- The normalized trace on the twelve blocks of the specified witness. -/
def blockTrace {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) :
    Matrix (Fin 12) (Fin 12) A →ₗ[ℂ] ℂ :=
  (1/12:ℂ) • τ.comp (Matrix.traceLinearMap (Fin 12) ℂ A)

end PolyCounterexample.TwoVariable
