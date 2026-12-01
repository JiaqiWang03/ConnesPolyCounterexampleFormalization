module

public import PolyCounterexample.Proof.Algebra.LambdaGroup
public import PolyCounterexample.Proof.OperatorAlgebra.GroupVonNeumann
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The free product specified in Theorem A.6. -/
abbrev FactorGroup := Monoid.Coprod Lambda (FreeGroup Bool)

/-- Include `Lambda` as the first factor of the specified free product. -/
def lambdaToFactor : Lambda →* FactorGroup := Monoid.Coprod.inl

/-- The concrete finite-factor characterization of a separable II₁ algebra:
a weakly closed, infinite-dimensional finite factor on a separable Hilbert
space. The normalized faithful positive trace is additionally specified as
the canonical vector functional, including its weak-operator continuity. -/
def SeparableII1GroupFactor (G : Type*) [Group G] : Prop :=
  TopologicalSpace.SeparableSpace (GroupHilbert G) ∧
  ¬ FiniteDimensional ℂ (groupVonNeumann G).toStarSubalgebra ∧
  (∀ T : GroupHilbert G →L[ℂ] GroupHilbert G,
    T ∈ groupVonNeumann G →
    (∀ S ∈ groupVonNeumann G, Commute T S) → T = regularTrace T • 1) ∧
  (∀ T : GroupHilbert G →L[ℂ] GroupHilbert G,
    T ∈ groupVonNeumann G → star T*T = 1 → T*star T = 1) ∧
  regularTrace (1 : GroupHilbert G →L[ℂ] GroupHilbert G) = 1 ∧
  (∀ T : GroupHilbert G →L[ℂ] GroupHilbert G, 0 ≤ (regularTrace (star T*T)).re) ∧
  (∀ T : GroupHilbert G →L[ℂ] GroupHilbert G,
    T ∈ groupVonNeumann G → regularTrace (star T*T) = 0 → T = 0) ∧
  (∀ S T : GroupHilbert G →L[ℂ] GroupHilbert G,
    S ∈ groupVonNeumann G → T ∈ groupVonNeumann G → regularTrace (S*T) = regularTrace (T*S)) ∧
  IsClosed {T : GroupHilbert G →WOT[ℂ] GroupHilbert G | T.toCLM ∈ groupVonNeumann G} ∧
  Continuous (fun T : GroupHilbert G →WOT[ℂ] GroupHilbert G => regularTrace T.toCLM)

/-- The specified countable group and its separable II₁ group-factor conditions. -/
def SpecifiedFactor : Prop := Countable FactorGroup ∧ SeparableII1GroupFactor FactorGroup

end PolyCounterexample.GroupModel
