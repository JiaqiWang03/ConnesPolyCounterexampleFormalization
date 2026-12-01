module

public import PolyCounterexample.Proof.OperatorAlgebra.UltrapowerTrace
public import PolyCounterexample.Proof.OperatorAlgebra.HyperfinitePolynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TracialUltrapower

open GroupModel Filter
open scoped Topology ComplexOrder BoundedContinuousFunction
variable {G : Type*} [Group G] (U : Ultrafilter ℕ)

/-- Evaluate a bounded sequence at one index as an algebra homomorphism. -/
def sequenceEvaluation (n : ℕ) : BoundedSequence G →ₐ[ℂ] FactorAlgebra G where
  toFun s := s n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Every selfadjoint quotient element has a pointwise-selfadjoint bounded representative. -/
theorem selfAdjoint_lift (x : Algebra (G := G) U) (hx : IsSelfAdjoint x) :
    ∃ s : BoundedSequence G, quotientMap (G := G) U s = x ∧ ∀ n, IsSelfAdjoint (s n) := by
  obtain ⟨s,hs⟩ := quotientMap_surjective U x
  refine ⟨(1/2:ℂ) • (s+star s),?_,?_⟩
  · rw [map_smul,map_add,map_star,hs,hx.star_eq]
    module
  · intro n
    change star ((1/2:ℂ) • (s n+star (s n))) = (1/2:ℂ) • (s n+star (s n))
    simp [star_smul,add_comm]

/-- Polynomial traces of bounded representatives converge to the quotient trace of the evaluation. -/
theorem polynomial_evaluation_tendsto {N : ℕ} (S : Fin N → BoundedSequence G) (p : MultiPolynomial N ℂ) :
    Tendsto (fun n => factorTrace (multiEval (fun i => S i n) p)) (U : Filter ℕ)
      (𝓝 (trace (G := G) U (multiEval (quotientMap (G := G) U ∘ S) p))) := by
  have he (n : ℕ) : multiEval (fun i => S i n) p = (multiEval S p) n :=
    (multiEval_map (sequenceEvaluation (G := G) n) S p).symm
  simp_rw [he]
  erw [← multiEval_map (quotientMap (G := G) U).toAlgHom S p]
  exact trace_quotientMap_tendsto U (multiEval S p)

/-- Trace lower bounds pass from the concrete factor to its trace ultrapower,
using selfadjoint bounded representatives. -/
theorem polynomial_lower_bound_of_factor {N : ℕ} (p : MultiPolynomial N ℂ) (r : ℝ)
    (hp : ∀ T : Fin N → FactorAlgebra G, (∀ i, IsSelfAdjoint (T i)) →
      r ≤ (factorTrace (multiEval T p)).re)
    (X : Fin N → Algebra (G := G) U) (hX : ∀ i, IsSelfAdjoint (X i)) :
    r ≤ (trace (G := G) U (multiEval X p)).re := by
  choose S hS hsa using fun i => selfAdjoint_lift (G := G) U (X i) (hX i)
  have he : quotientMap (G := G) U ∘ S = X := funext hS
  have ht := polynomial_evaluation_tendsto (G := G) U S p
  rw [he] at ht
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
  exact Eventually.of_forall (fun n => hp (fun i => S i n) (fun i => hsa i n))

end PolyCounterexample.TracialUltrapower

namespace PolyCounterexample.HyperfiniteModel

open GroupModel
open scoped ComplexOrder

/-- The proved matrix lower bound for the factor, in its intrinsic algebra. -/
theorem factor_polynomial_lower_bound {N : ℕ} (p : MultiPolynomial N ℂ) (r : ℝ)
    (hp : ∀ d : ℕ, 0 < d → ∀ X : Fin N → Mat d, (∀ i, IsSelfAdjoint (X i)) →
      r ≤ (normalizedTrace (multiEval X p)).re)
    (S : Fin N → FactorAlgebra Group) (hsa : ∀ i, IsSelfAdjoint (S i)) :
    r ≤ (factorTrace (multiEval S p)).re := by
  let T : Fin N → GroupHilbert Group →L[ℂ] GroupHilbert Group := fun i => S i
  have hbound := polynomial_lower_bound p r hp T
    (fun i => (S i).property) (fun i => congrArg Subtype.val (hsa i).star_eq)
  have hm := multiEval_map (groupVonNeumann Group).toStarSubalgebra.subtype.toAlgHom S p
  change ((multiEval S p : FactorAlgebra Group) : GroupHilbert Group →L[ℂ] GroupHilbert Group) = multiEval T p at hm
  change r ≤ (regularTrace ((multiEval S p : FactorAlgebra Group) : GroupHilbert Group →L[ℂ] GroupHilbert Group)).re
  rw [hm]
  exact hbound

end PolyCounterexample.HyperfiniteModel
