module

public import PolyCounterexample.Spec.II1Factor
public import PolyCounterexample.Proof.Algebra.FinitaryPermutations
public import PolyCounterexample.Spec.MatrixMoments

@[expose] public noncomputable section
namespace PolyCounterexample

open Filter GroupModel
open scoped Topology

/-- An increasing sequence of finite-dimensional unital star subalgebras
whose union is strongly dense in the given concrete von Neumann algebra. -/
def IsHyperfinite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
    (∀ n, FiniteDimensional ℂ (A n)) ∧ (∀ n, A n ≤ M.toStarSubalgebra) ∧
    ∀ T : H →L[ℂ] H, T ∈ M → ∃ S : ℕ → H →L[ℂ] H,
      (∀ n, S n ∈ A n) ∧ (∀ n, ‖S n‖ ≤ ‖T‖) ∧
      ∀ v, Tendsto (fun n => S n v) atTop (𝓝 (T v))

/-- The concrete hyperfinite group factor and its finite-dimensional approximation. -/
def ConcreteHyperfiniteFactor : Prop :=
  SeparableII1GroupFactor HyperfiniteModel.Group ∧
    IsHyperfinite (groupVonNeumann HyperfiniteModel.Group)

/-- Matrix approximation of arbitrary six-tuple moments in the hyperfinite factor. -/
def ConcreteFactorMatrixMoments : Prop :=
  ∀ T : Fin 6 → GroupHilbert HyperfiniteModel.Group →L[ℂ] GroupHilbert HyperfiniteModel.Group,
    (∀ i, T i ∈ groupVonNeumann HyperfiniteModel.Group) →
    (∀ i, IsSelfAdjoint (T i)) → (∀ i, ‖T i‖ ≤ 1) →
    MatrixMomentApproximation (fun w => regularTrace (FreeMonoid.lift T w))

end PolyCounterexample
