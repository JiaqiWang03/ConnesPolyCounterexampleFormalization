module

public import PolyCounterexample.Proof.Algebra.LambdaGroup
public import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.LaurentModel

instance countableUnits {M : Type*} [Monoid M] [Countable M] : Countable Mˣ :=
  Units.val_injective.countable

instance countableMatrix {m n R : Type*} [Finite m] [Finite n] [Countable R] :
    Countable (Matrix m n R) := inferInstanceAs (Countable (m → n → R))

instance countableSemidirect {N G : Type*} [Group N] [Group G]
    [Countable N] [Countable G] (φ : G →* MulAut N) : Countable (N ⋊[φ] G) :=
  Countable.of_equiv (N × G) SemidirectProduct.equivProd.symm

instance countableCoprod {G H : Type*} [Group G] [Group H]
    [Countable G] [Countable H] : Countable (Monoid.Coprod G H) := by
  unfold Monoid.Coprod Con.Quotient
  infer_instance

instance countableCoprodI {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [Countable ι] [∀ i, Countable (G i)] : Countable (Monoid.CoprodI G) := by
  unfold Monoid.CoprodI Con.Quotient
  infer_instance

instance countablePushoutI {ι : Type*} {G : ι → Type*} {H : Type*}
    [∀ i, Group (G i)] [Group H] [Countable ι] [∀ i, Countable (G i)] [Countable H]
    (φ : ∀ i, H →* G i) : Countable (Monoid.PushoutI φ) := by
  unfold Monoid.PushoutI Con.Quotient
  infer_instance

instance countableCentralizerFactor {G : Type*} [Group G] [Countable G]
    (H : Subgroup G) (b : Bool) : Countable (CentralizerExtension.Factor H b) := by
  cases b <;> dsimp [CentralizerExtension.Factor] <;> infer_instance

instance countableLaurentGL : Countable LaurentGL :=
  inferInstanceAs (Countable (Matrix Axis Axis Laurent)ˣ)

instance countableIntegralGroup : Countable IntegralGroup :=
  inferInstanceAs (Countable (Matrix Axis Axis ℤ)ˣ)

instance countableEnlargedBase : Countable EnlargedBaseGroup := by infer_instance

instance countableEnlargedGamma : Countable EnlargedGamma := by infer_instance

instance countableSecondFactor : Countable SecondFactor := by infer_instance

instance countableLambdaFactor (b : Bool) : Countable (LambdaFactor b) := by
  cases b <;> dsimp [LambdaFactor] <;> infer_instance

instance countableLambda : Countable Lambda := by infer_instance

instance nontrivialLambda : Nontrivial Lambda := ⟨⟨lambdaSignal,1,lambdaSignal_ne_one⟩⟩

end PolyCounterexample.GroupModel
