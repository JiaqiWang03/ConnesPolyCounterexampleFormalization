module

public import PolyCounterexample.Proof.Algebra.GluingEmbedding
public import PolyCounterexample.Proof.Algebra.GluingRange
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The two factors in the pushout presentation of `Lambda`. -/
def LambdaFactor : Bool → Type
  | false => EnlargedGamma
  | true => SecondFactor

instance lambdaFactorGroup (b : Bool) : Group (LambdaFactor b) := by
  cases b <;> dsimp [LambdaFactor] <;> infer_instance

/-- The gluing homomorphisms used in the pushout presentation. -/
def lambdaGluing : (b : Bool) → GluingFactor →* LambdaFactor b
  | false => gluingToGamma
  | true => gluingToSecond

/-- Λ from (2.13), using the explicit faithful maps out of H₀ ⋊ ⟨q⟩. -/
abbrev Lambda := Monoid.PushoutI lambdaGluing

/-- The inclusion of the enlarged factor into `Lambda`. -/
def gammaInLambda : EnlargedGamma →* Lambda := Monoid.PushoutI.of (φ := lambdaGluing) false

/-- The inclusion of the second factor into `Lambda`. -/
def secondInLambda : SecondFactor →* Lambda := Monoid.PushoutI.of (φ := lambdaGluing) true

/-- Both gluing homomorphisms in the pushout presentation are injective. -/
theorem lambdaGluing_injective (b : Bool) : Function.Injective (lambdaGluing b) := by
  cases b
  · exact gluingToGamma_injective
  · exact gluingToSecond_injective

/-- The enlarged-factor inclusion into `Lambda` is injective. -/
theorem gammaInLambda_injective : Function.Injective gammaInLambda :=
  Monoid.PushoutI.of_injective lambdaGluing_injective false

/-- The second-factor inclusion into `Lambda` is injective. -/
theorem secondInLambda_injective : Function.Injective secondInLambda :=
  Monoid.PushoutI.of_injective lambdaGluing_injective true

/-- The two images of the gluing subgroup agree in `Lambda`. -/
theorem lambda_identified (g : GluingFactor) :
    gammaInLambda (gluingToGamma g) = secondInLambda (gluingToSecond g) :=
  (Monoid.PushoutI.of_apply_eq_base lambdaGluing false g).trans
    (Monoid.PushoutI.of_apply_eq_base lambdaGluing true g).symm

/-- The second-factor reflection in `Lambda`. -/
def lambdaS : Lambda := secondInLambda (SemidirectProduct.inr secondSwap)

/-- The common reflection in `Lambda`. -/
def lambdaQ : Lambda := gammaInLambda qGamma

/-- The distinguished central root in `Lambda`. -/
def lambdaZ : Lambda := gammaInLambda (enlargedBase (enlargedZ 0))

/-- The first three-root generator in `Lambda`. -/
def lambdaX : Lambda := gammaInLambda (threeRootInGamma ⟨xMatrix,x_mem_threeRoot⟩)

/-- The signal element in `Lambda`. -/
def lambdaSignal : Lambda := gammaInLambda enlargedSignal

/-- The signal element of `Lambda` is nontrivial. -/
theorem lambdaSignal_ne_one : lambdaSignal ≠ 1 := by
  intro he
  apply enlargedSignal_ne_one
  apply gammaInLambda_injective
  simpa only [map_one, lambdaSignal] using he

/-- The signal element of `Lambda` has the required negative group trace. -/
theorem lambda_signal_trace : groupTrace (groupUnit lambdaSignal) = 0 :=
  groupTrace_groupUnit lambdaSignal_ne_one

/-- Expresses the common reflection through the second pushout factor. -/
theorem lambdaQ_as_second : lambdaQ = secondInLambda (SemidirectProduct.inr firstSwap) := by
  rw [lambdaQ, ← gluingToGamma_reflection, lambda_identified]
  congr 1

/-- Expresses the designated root through the second pushout factor. -/
theorem lambdaRoot_as_second (g : threeRootSubgroup) :
    gammaInLambda (threeRootInGamma g) = secondInLambda (SemidirectProduct.inl g) := by
  rw [← gluingToGamma_inl, lambda_identified]
  congr 1

/-- The second-factor reflection in `Lambda` squares to one. -/
theorem lambdaS_square : lambdaS*lambdaS = 1 := by
  have hs : secondSwap*secondSwap = 1 := by decide
  rw [lambdaS, ← map_mul, ← map_mul, hs, map_one, map_one]

/-- The product of the common and second reflections has order dividing three. -/
theorem lambdaQS_cube : (lambdaQ*lambdaS)^3 = 1 := by
  have hs : (firstSwap*secondSwap)^3 = 1 := by decide
  rw [lambdaQ_as_second, lambdaS, ← map_mul, ← map_mul, ← map_pow, ← map_pow,
    hs, map_one, map_one]

/-- Conjugation by `lambdaS` exchanges the designated central and three-root generators. -/
theorem lambdaS_swaps_z_x : lambdaS*lambdaZ*lambdaS = lambdaX := by
  have hz : lambdaZ = gammaInLambda (threeRootInGamma ⟨zMatrix 0,z_mem_threeRoot⟩) := rfl
  rw [hz, lambdaX, lambdaRoot_as_second, lambdaRoot_as_second, lambdaS,
    ← map_mul, ← map_mul]
  apply congrArg secondInLambda
  have hs : secondSwap⁻¹ = secondSwap := by decide
  have he := (SemidirectProduct.inl_aut (φ := threeRootAction) secondSwap
    ⟨zMatrix 0,z_mem_threeRoot⟩).symm
  rw [hs, threeRootAction_second] at he
  exact he.trans (congrArg SemidirectProduct.inl (Subtype.ext swapReflection_z))

end PolyCounterexample.GroupModel
