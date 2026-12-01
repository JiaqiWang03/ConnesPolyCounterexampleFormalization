module

public import PolyCounterexample.Proof.OperatorAlgebra.CompressionWords
public import PolyCounterexample.Spec.MatrixMoments
public import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.HyperfiniteModel

open GroupModel Matrix Filter
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
local instance momentLevelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _
local instance momentLevelDecEq (n : ℕ) : DecidableEq (level n) := Classical.decEq _

/-- Reindex a level matrix by the canonical finite type, preserving the star-algebra structure. -/
def levelReindex (n : ℕ) : Matrix (level n) (level n) ℂ ≃⋆ₐ[ℂ] Mat (Fintype.card (level n)) :=
  CStarMatrix.ofMatrixStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ ℂ (Fintype.equivFin (level n)))

/-- Reindexing identifies normalized matrix trace with the normalized level trace. -/
theorem levelReindex_trace (n : ℕ) (A : Matrix (level n) (level n) ℂ) :
    normalizedTrace (levelReindex n A) = (Fintype.card (level n) : ℂ)⁻¹*Matrix.trace A := by
  unfold normalizedTrace
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (level n)).symm (fun i => A i i)

/-- The finite matrix approximant of an operator at level `n`. -/
def approximant (n : ℕ) (T : GroupHilbert Group →L[ℂ] GroupHilbert Group) :
    Mat (Fintype.card (level n)) := levelReindex n (levelMatrix n T)

/-- Compression preserves selfadjointness. -/
theorem approximant_selfAdjoint (n : ℕ) (T : GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (approximant n T) := by
  change star (levelReindex n (levelMatrix n T)) = _
  rw [← map_star]
  congr 1
  exact (compressionMatrix_star _ _ T).symm.trans (congrArg (compressionMatrix _ _) hT)

/-- The matrix approximant has norm bounded by the original operator norm. -/
theorem approximant_norm_le (n : ℕ) (T : GroupHilbert Group →L[ℂ] GroupHilbert Group) :
    ‖approximant n T‖ ≤ ‖T‖ := by
  rw [approximant,StarAlgEquiv.norm_map]
  exact compressionMatrix_norm_le _ _ T

/-- Normalized traces of approximant words converge to the regular trace of the original word. -/
theorem approximant_word_tendsto {I : Type*}
    (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : ∀ i, T i ∈ groupVonNeumann Group) (w : List I) :
    Tendsto (fun n => normalizedTrace ((w.map (approximant n ∘ T)).prod)) atTop
      (𝓝 (regularTrace ((w.map T).prod))) := by
  have he (n : ℕ) : (w.map (approximant n ∘ T)).prod =
      levelReindex n ((w.map (levelMatrix n ∘ T)).prod) := by
    rw [map_list_prod,List.map_map]
    rfl
  simp_rw [he,levelReindex_trace]
  exact levelMatrix_word_tendsto T hT w

/-- Every finite set of moments in the concrete locally finite group factor
is approximated by actual finite matrices, preserving selfadjoint contractions. -/
theorem matrix_moment_approximation (T : Fin 6 → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hmem : ∀ i, T i ∈ groupVonNeumann Group) (hsa : ∀ i, IsSelfAdjoint (T i))
    (hnorm : ∀ i, ‖T i‖ ≤ 1) :
    MatrixMomentApproximation (fun w => regularTrace (FreeMonoid.lift T w)) := by
  intro k ε hε
  have he : ∀ w : List (Fin 6), w.length ≤ k → ∀ᶠ n in atTop,
      ‖normalizedTrace ((w.map (approximant n ∘ T)).prod)-regularTrace ((w.map T).prod)‖ < ε := by
    intro w _
    exact (Metric.tendsto_nhds.mp (approximant_word_tendsto T hmem w) ε hε).mono
      (fun _ h => by simpa only [dist_eq_norm] using h)
  have hall := (List.finite_length_le (Fin 6) k).eventually_all.mpr he
  obtain ⟨n,hn⟩ := hall.exists
  refine ⟨Fintype.card (level n),Fintype.card_pos,approximant n ∘ T,
    fun i => approximant_selfAdjoint n (T i) (hsa i),
    fun i => (approximant_norm_le n (T i)).trans (hnorm i),?_⟩
  intro w hw
  simpa only [FreeMonoid.lift_apply] using hn (FreeMonoid.toList w) hw

end PolyCounterexample.HyperfiniteModel
