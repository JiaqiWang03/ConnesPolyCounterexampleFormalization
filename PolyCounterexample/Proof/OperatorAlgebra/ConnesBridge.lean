module

public import PolyCounterexample.Spec.ConnesEmbedding
public import PolyCounterexample.Proof.OperatorAlgebra.UltrapowerPolynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel
open scoped ComplexOrder

/-- Trace-preserving star embeddings transfer polynomial trace lower bounds to their source algebra. -/
theorem trace_embedding_polynomial_bound {G H : Type*} [Group G] [Group H]
    (U : Ultrafilter ℕ) {N : ℕ} (p : MultiPolynomial N ℂ) (r : ℝ)
    (hp : ∀ T : Fin N → FactorAlgebra H, (∀ i, IsSelfAdjoint (T i)) →
      r ≤ (factorTrace (multiEval T p)).re)
    (φ : FactorAlgebra G →⋆ₐ[ℂ] TracialUltrapower.Algebra (G := H) U)
    (htrace : ∀ x, TracialUltrapower.trace (G := H) U (φ x) = factorTrace x)
    (S : Fin N → FactorAlgebra G) (hS : ∀ i, IsSelfAdjoint (S i)) :
    r ≤ (factorTrace (multiEval S p)).re := by
  have hX : ∀ i, IsSelfAdjoint ((φ ∘ S) i) := by
    intro i
    change star (φ (S i)) = φ (S i)
    exact (φ.map_star' (S i)).symm.trans (congrArg φ (hS i).star_eq)
  have hb := TracialUltrapower.polynomial_lower_bound_of_factor (G := H) U p r hp (φ ∘ S) hX
  have hm : φ (multiEval S p) = multiEval (φ ∘ S) p := multiEval_map φ.toAlgHom S p
  have ht := (congrArg (TracialUltrapower.trace (G := H) U) hm).symm.trans (htrace (multiEval S p))
  exact hb.trans_eq (congrArg Complex.re ht)

/-- A genuine trace obstruction to an embedding into the trace ultrapower.
The matrix-positivity implication is proved through finite compression and
bounded sequence lifts, rather than used as the definition of embeddability. -/
theorem not_connesEmbeddable_of_polynomial {G : Type*} [Group G] {N : ℕ}
    (p : MultiPolynomial N ℂ)
    (hp : ∀ d : ℕ, 0 < d → ∀ X : Fin N → Mat d, (∀ i, IsSelfAdjoint (X i)) →
      0 ≤ (normalizedTrace (multiEval X p)).re)
    (T : Fin N → GroupHilbert G →L[ℂ] GroupHilbert G)
    (hmem : ∀ i, T i ∈ groupVonNeumann G) (hsa : ∀ i, IsSelfAdjoint (T i))
    (hneg : (regularTrace (multiEval T p)).re < 0) : ¬ ConnesEmbeddable G := by
  rintro ⟨U,_,φ,_,htrace⟩
  let S : Fin N → FactorAlgebra G := fun i => ⟨T i,hmem i⟩
  have hS : ∀ i, IsSelfAdjoint (S i) := by
    intro i
    apply Subtype.ext
    exact (hsa i).star_eq
  have hb := trace_embedding_polynomial_bound U p 0
    (HyperfiniteModel.factor_polynomial_lower_bound p 0 hp) φ htrace S hS
  have hm := multiEval_map (groupVonNeumann G).toStarSubalgebra.subtype.toAlgHom S p
  change ((multiEval S p : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G) = multiEval T p at hm
  change 0 ≤ (regularTrace ((multiEval S p : FactorAlgebra G) : GroupHilbert G →L[ℂ] GroupHilbert G)).re at hb
  rw [hm] at hb
  exact (not_lt_of_ge hb) hneg

end PolyCounterexample
