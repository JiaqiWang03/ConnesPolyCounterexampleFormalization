module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The algebraic data of a normalized positive tracial functional. The
estimates proved for this structure require neither finite dimension nor
commutation of the selected input operators. -/
structure NormalizedTracialFunctional (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  trace : A →ₗ[ℂ] ℂ
  normalized : trace 1 = 1
  hermitian : ∀ x, trace (star x) = star (trace x)
  positive : ∀ x, 0 ≤ (trace (star x*x)).re
  tracial : ∀ x y, trace (x*y) = trace (y*x)

/-- The normalized tracial `L²` norm induced by `τ`. -/
def traceTwoNorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (τ : NormalizedTracialFunctional A) (x : A) : ℝ := Real.sqrt (τ.trace (star x*x)).re

end PolyCounterexample
