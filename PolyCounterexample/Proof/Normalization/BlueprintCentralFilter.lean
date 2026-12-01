module

public import PolyCounterexample.Spec.SectionFour
public import PolyCounterexample.Spec.SectionThree
public import PolyCounterexample.Proof.Normalization.CenterInvariance
public import PolyCounterexample.Proof.Normalization.AbelianPartitionAlgebra
public import PolyCounterexample.Proof.Normalization.MarkovPartition
public import ThomGame.Analysis.MatrixMarkovBimodule
public import ThomGame.Analysis.MatrixMarkovProjectionImprovement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} [NeZero d] [NeZero m]

theorem matrixLazyMarkov_pow_trace_positive (V : Fin m → UnitaryMatrix d) (l : ℕ)
    (X : CMatrix d) :
    0 ≤ (normalizedTrace (star X * (matrixLazyMarkov V ^ l) X)).re := by
  let T := lazyHilbertAverage (fun j ↦ matrixConjugationHilbertEquiv (V j))
  have hT : 0 ≤ T ^ l := CStarAlgebra.pow_nonneg T l (lazyHilbertAverage_nonneg _)
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_left
    (finiteMatrixHilbertEquiv d X)
  have hr := (Complex.nonneg_iff.mp h).1
  calc
    0 ≤ (inner ℂ ((T ^ l) (finiteMatrixHilbertEquiv d X))
      (finiteMatrixHilbertEquiv d X)).re := hr
    _ = (inner ℂ (finiteMatrixHilbertEquiv d X) ((T ^ l) (finiteMatrixHilbertEquiv d X))).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    _ = _ := by simp only [T, ← matrixLazyMarkov_pow_hilbert, finiteMatrixHilbert_inner]

namespace MatrixAbelianAtoms

variable {A : StarSubalgebra ℂ (CMatrix d)} (S : MatrixAbelianAtoms A)

/-- The weighted edge matrix of the Markov power compressed to the abelian algebra. -/
def centralWeight (V : Fin m → UnitaryMatrix d) (l : ℕ) (i j : Fin S.count) : ℝ :=
  (normalizedTrace (S.proj i * (matrixLazyMarkov V ^ l) (S.proj j))).re

omit [NeZero d] [NeZero m] in
theorem centralWeight_nonneg (V : Fin m → UnitaryMatrix d) (l : ℕ) (i j : Fin S.count) :
    0 ≤ S.centralWeight V l i j :=
  (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ (S.projection i).nonneg
    (matrixLazyMarkov_pow_nonneg V l _ (S.projection j).nonneg))).1

omit [NeZero m] in
theorem centralWeight_symm (V : Fin m → UnitaryMatrix d) (l : ℕ) (i j : Fin S.count) :
    S.centralWeight V l i j = S.centralWeight V l j i := by
  have h := matrixLazyMarkov_pow_pairing V l (S.proj i) (S.proj j)
  rw [← matrixLazyMarkov_pow_star, (S.projection i).isSelfAdjoint.star_eq,
    normalizedTrace_mul_comm] at h
  exact congrArg Complex.re h.symm

theorem centralWeight_row (V : Fin m → UnitaryMatrix d) (l : ℕ) (i : Fin S.count) :
    ∑ j, S.centralWeight V l i j = S.probability.mass i := by
  unfold centralWeight
  rw [← Complex.re_sum, ← normalizedTrace_sum, ← Matrix.mul_sum, ← map_sum,
    S.total, matrixLazyMarkov_pow_one, mul_one]
  rfl

omit [NeZero d] [NeZero m] in
theorem centralWeight_real (V : Fin m → UnitaryMatrix d) (l : ℕ) (i j : Fin S.count) :
    normalizedTrace (S.proj i * (matrixLazyMarkov V ^ l) (S.proj j)) =
      (S.centralWeight V l i j : ℂ) := by
  have h := normalizedTrace_mul_nonneg (S.proj i) ((matrixLazyMarkov V ^ l) (S.proj j))
    (S.projection i).nonneg (matrixLazyMarkov_pow_nonneg V l _ (S.projection j).nonneg)
  apply Complex.ext
  · rfl
  · simpa using (Complex.nonneg_iff.mp h).2.symm

/-- Compression of a lazy Markov power to the minimal projections of an abelian algebra. -/
def centralMarkov (V : Fin m → UnitaryMatrix d) (l : ℕ) :
    FiniteReversibleMarkov S.probability where
  kernel i j := S.centralWeight V l i j / S.probability.mass i
  nonneg i j := div_nonneg (S.centralWeight_nonneg V l i j) (S.probability.mass_pos i).le
  row_sum i := by
    rw [← Finset.sum_div, S.centralWeight_row, div_self (S.probability.mass_pos i).ne']
  balance i j := by
    rw [mul_div_cancel₀ _ (S.probability.mass_pos i).ne',
      mul_div_cancel₀ _ (S.probability.mass_pos j).ne']
    exact S.centralWeight_symm V l i j

/-- Encoding intertwines the compressed Markov action with conditional expectation. -/
theorem centralMarkov_encode (V : Fin m → UnitaryMatrix d) (l : ℕ) (f : Fin S.count → ℂ) :
    S.encode ((S.centralMarkov V l).action f) =
      matrixTraceProjection A ((matrixLazyMarkov V ^ l) (S.encode f)) := by
  rw [S.traceProjection_formula]
  congr 1
  funext i
  rw [FiniteReversibleMarkov.action_apply, S.encode_apply, map_sum, Matrix.mul_sum,
    normalizedTrace_sum]
  simp only [map_smul, Matrix.mul_smul, normalizedTrace_smul, Finset.sum_div, S.trace_atom,
    S.centralWeight_real]
  apply Finset.sum_congr rfl
  intro j _
  change (↑(S.centralWeight V l i j / S.probability.mass i) : ℂ) * f j = _
  rw [Complex.ofReal_div]
  ring

theorem centralMarkov_positive (V : Fin m → UnitaryMatrix d) (l : ℕ) :
    (S.centralMarkov V l).positive := by
  intro f
  rw [← S.encode_pairing, S.centralMarkov_encode,
    matrixTraceProjection_pairing A _ _ (S.encode_mem f)]
  exact matrixLazyMarkov_pow_trace_positive V l (S.encode f)

theorem centralMarkov_defect (V : Fin m → UnitaryMatrix d) (l : ℕ) {δ₁ δ₂ : ℝ}
    (hiter : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm ((matrixLazyMarkov V ^ (2 * l)) X - (matrixLazyMarkov V ^ l) X) ≤ δ₁)
    (hcenter : ∀ X ∈ A, matrixOpNorm X ≤ 1 →
      hsNorm ((matrixLazyMarkov V ^ l) X -
        matrixTraceProjection A ((matrixLazyMarkov V ^ l) X)) ≤ δ₂)
    (f : Fin S.count → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    S.probability.norm ((S.centralMarkov V l).action ((S.centralMarkov V l).action f) -
      (S.centralMarkov V l).action f) ≤ δ₁ + δ₂ := by
  rw [← S.encode_hsNorm, map_sub, S.centralMarkov_encode, S.centralMarkov_encode]
  let X := S.encode f
  have hpow : (matrixLazyMarkov V ^ l) ((matrixLazyMarkov V ^ l) X) =
      (matrixLazyMarkov V ^ (2 * l)) X := by
    rw [← Module.End.mul_apply, ← pow_add, two_mul]
  have he : matrixTraceProjection A ((matrixLazyMarkov V ^ l)
        (matrixTraceProjection A ((matrixLazyMarkov V ^ l) X))) -
      matrixTraceProjection A ((matrixLazyMarkov V ^ l) X) =
      matrixTraceProjection A (((matrixLazyMarkov V ^ (2 * l)) X - (matrixLazyMarkov V ^ l) X) +
        (matrixLazyMarkov V ^ l)
          (matrixTraceProjection A ((matrixLazyMarkov V ^ l) X) - (matrixLazyMarkov V ^ l) X)) := by
    simp only [map_add, map_sub, hpow]
    abel
  have hX : X ∈ A := S.encode_mem f
  have hnX : matrixOpNorm X ≤ 1 := S.encode_contraction f hf
  have hfirst : hsNorm (matrixTraceProjection A
      ((matrixLazyMarkov V ^ (2 * l)) X - (matrixLazyMarkov V ^ l) X)) ≤ δ₁ :=
    (matrixTraceProjection_hsNorm_le A _).trans (hiter X hnX)
  have hc := hcenter X hX hnX
  rw [hsNorm_sub_comm] at hc
  have hsecond : hsNorm (matrixTraceProjection A ((matrixLazyMarkov V ^ l)
      (matrixTraceProjection A ((matrixLazyMarkov V ^ l) X) -
        (matrixLazyMarkov V ^ l) X))) ≤ δ₂ :=
    (matrixTraceProjection_hsNorm_le A _).trans
      ((matrixLazyMarkov_pow_hsNorm_le V l _).trans hc)
  rw [he, map_add]
  calc
    _ ≤ hsNorm (matrixTraceProjection A
        ((matrixLazyMarkov V ^ (2 * l)) X - (matrixLazyMarkov V ^ l) X)) +
      hsNorm (matrixTraceProjection A ((matrixLazyMarkov V ^ l)
        (matrixTraceProjection A ((matrixLazyMarkov V ^ l) X) - (matrixLazyMarkov V ^ l) X))) :=
      hsNorm_add_le _ _
    _ ≤ δ₁ + δ₂ := add_le_add hfirst hsecond

/-- The finite Markov partition theorem transported back to matrix atoms. -/
theorem centralMarkov_partition (V : Fin m → UnitaryMatrix d) (l : ℕ) {ζ δ : ℝ}
    (hζ : 0 < ζ) (hζ₁ : ζ < 1) (hbudget : δ ≤ ζ^12 / 2^42)
    (hdefect : ∀ f : Fin S.count → ℂ, (∀ i, ‖f i‖ ≤ 1) →
      S.probability.norm ((S.centralMarkov V l).action ((S.centralMarkov V l).action f) -
        (S.centralMarkov V l).action f) ≤ δ) :
    ∃ C : StarSubalgebra ℂ (CMatrix d), C ≤ A ∧
      ∀ X ∈ A, matrixOpNorm X ≤ 1 →
        hsNorm (matrixTraceProjection A ((matrixLazyMarkov V ^ l) X) -
          matrixTraceProjection C X) ≤ ζ := by
  obtain ⟨s, hs⟩ := markov_partition_estimate S.count S.probability (S.centralMarkov V l)
    (S.centralMarkov_positive V l) ζ hζ hζ₁ (fun f hf ↦ (hdefect f hf).trans hbudget)
  refine ⟨S.partitionAlgebra s, S.partitionAlgebra_le s, ?_⟩
  intro X hX hnX
  obtain ⟨f, hfX⟩ := S.spans X hX
  change S.encode f = X at hfX
  have hf : ∀ i, ‖f i‖ ≤ 1 := S.coefficients_contraction f (by rwa [hfX])
  simpa only [← S.encode_hsNorm, map_sub, S.centralMarkov_encode, S.encodeAverage_eq_projection,
    hfX] using hs f hf

end MatrixAbelianAtoms

end PolyCounterexample.Normalization

namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open PolyCounterexample.Normalization
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Central filtering follows from one-sided mixing and the energy iteration estimates. -/
theorem central_filter (hmix : OneSidedMixing)
    (henergy : PolyCounterexample.BlueprintEnergyIteration) :
    CentralFilter := by
  intro d m _ _ V lam r hl0 hl1 hr hin l n hl hn η hη A hV
  dsimp only
  have hm := hmix d m V lam r hl0 hl1 hr hin l n hl hn
  have hf := (le_max_left _ _).trans hm
  have hb := (le_max_right _ _).trans hm
  have hcenter (z : CMatrix d) (hz : z ∈ starSubalgebraCenter A) (hnz : matrixOpNorm z ≤ 1) :
      hsNorm ((matrixLazyMarkov V ^ l) z -
        matrixTraceProjection (starSubalgebraCenter A) ((matrixLazyMarkov V ^ l) z)) ≤
        2 * mixingError lam r l n + 3 * (n : ℝ) * η :=
    center_distance_of_mixing A V (matrixLazyMarkov V ^ l) n hη hV hf hb z hz hnz
  refine ⟨hcenter, ?_⟩
  intro ζ hζ hζ₁ hbudget
  let Z := starSubalgebraCenter A
  have hcomm : ∀ X ∈ Z, ∀ Y ∈ Z, X * Y = Y * X := by
    intro X hX Y hY
    have hy := (mem_starSubalgebraCenter_iff A Y).mp hY
    have hx := (mem_starSubalgebraCenter_iff A X).mp hX
    exact hy.2 X hx.1
  obtain ⟨S⟩ := exists_matrixAbelianAtoms Z hcomm
  have hiter : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm ((matrixLazyMarkov V ^ (2 * l)) X - (matrixLazyMarkov V ^ l) X) ≤
        l * mixingBeta lam r l := by
    intro X hnX
    exact (henergy d m V lam r hl0 hl1 hr hin X hnX).2 l hl |>.2
  have hdefect : ∀ f : Fin S.count → ℂ, (∀ i, ‖f i‖ ≤ 1) →
      S.probability.norm ((S.centralMarkov V l).action ((S.centralMarkov V l).action f) -
        (S.centralMarkov V l).action f) ≤ l * mixingBeta lam r l +
          (2 * mixingError lam r l n + 3 * (n : ℝ) * η) := by
    intro f hf
    exact S.centralMarkov_defect V l hiter hcenter f hf
  obtain ⟨C, hC, happrox⟩ := S.centralMarkov_partition V l hζ hζ₁ hbudget hdefect
  refine ⟨C, hC, ?_⟩
  intro z hz hnz
  have htri := hsNorm_add_le
    ((matrixLazyMarkov V ^ l) z - matrixTraceProjection Z ((matrixLazyMarkov V ^ l) z))
    (matrixTraceProjection Z ((matrixLazyMarkov V ^ l) z) - matrixTraceProjection C z)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add (hcenter z hz hnz) (happrox z hz hnz))

end PolyCounterexample.Blueprint
