module

public import PolyCounterexample.Proof.OperatorAlgebra.UltrapowerTrace
public import PolyCounterexample.Spec.HyperfiniteFactor

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel Filter

/-- Trace-preserving embedding into the tracial ultrapower of the concrete
hyperfinite II₁ factor. The target is the quotient of uniformly bounded
operator sequences by the trace-null ideal; matrix approximability is not
part of this definition. The ultrafilter contains every cofinite tail. -/
def ConnesEmbeddable (G : Type*) [Group G] : Prop :=
  ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    ∃ φ : FactorAlgebra G →⋆ₐ[ℂ] TracialUltrapower.Algebra (G := HyperfiniteModel.Group) U,
      Function.Injective φ ∧ ∀ x, TracialUltrapower.trace U (φ x) = factorTrace x

/-- Neither original source group admits the specified trace-preserving embedding. -/
def OriginalConnesObstruction : Prop :=
  ¬ ConnesEmbeddable Lambda ∧ ¬ ConnesEmbeddable FactorGroup

end PolyCounterexample
