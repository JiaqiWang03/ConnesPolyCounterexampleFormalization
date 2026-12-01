module

public import PolyCounterexample.Proof.Algebra.AnalyticFreeAlgebra
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Analytic

variable {n : ℕ}

/-- Dilation scales a monomial coefficient by the radius raised to the word length. -/
theorem dilate_single (r : ℝ) (w : MultiWord n) (c : ℂ) :
    dilate r (MonoidAlgebra.single w c) = MonoidAlgebra.single w (c*(r:ℂ)^w.toList.length) := by
  rw [dilate,multiEval_single]
  have he : FreeMonoid.lift (fun i => (r:ℂ) • multiVariable (R := ℂ) i) w =
      (r:ℂ)^w.toList.length • MonoidAlgebra.single w 1 := by
    rw [FreeMonoid.lift_apply]
    have hm : w.toList.map (fun i => (r:ℂ) • multiVariable (R := ℂ) i) =
        (w.toList.map (fun i => multiVariable (R := ℂ) i)).map ((r:ℂ) • ·) := by simp
    rw [hm,← List.smul_prod,List.length_map,← FreeMonoid.lift_apply,lift_variables]
  rw [he,smul_smul,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]

/-- Dilation multiplies each coefficient by the radius raised to its word length. -/
theorem dilate_coeff (r : ℝ) (p : MultiPolynomial n ℂ) (w : MultiWord n) :
    (dilate r p).coeff w = p.coeff w*(r:ℂ)^w.toList.length := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq,add_mul]
  | single v c =>
    rw [dilate_single]
    by_cases hv : v = w
    · subst v
      simp
    · simp [MonoidAlgebra.coeff_single,Finsupp.single_apply,hv]

/-- The defining analytic coefficient seminorm, for each nonnegative radius. -/
def radiusNorm (r : ℝ) (p : MultiPolynomial n ℂ) : ℝ :=
  p.coeff.sum (fun w c => ‖c‖*r^w.toList.length)

/-- Dilation converts the coefficient norm into the corresponding radius seminorm. -/
theorem dilate_norm (r : ℝ) (hr : 0 ≤ r) (p : MultiPolynomial n ℂ) :
    coefficientNorm (dilate r p) = radiusNorm r p := by
  classical
  have hs : (dilate r p).coeff.support ⊆ p.coeff.support := by
    intro w hw
    rw [Finsupp.mem_support_iff,dilate_coeff] at hw
    exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hw)
  rw [coefficientNorm,Finsupp.sum_of_support_subset _ hs _ (by simp)]
  simp only [radiusNorm,Finsupp.sum,dilate_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

/-- The norm of a radius embedding is its radius seminorm. -/
theorem radiusEmbedding_norm (k : ℕ) (p : MultiPolynomial n ℂ) :
    ‖radiusEmbedding k p‖ = radiusNorm (k+1:ℝ) p := by
  change ‖CoefficientCompletion.ofPolynomial (dilate (k+1) p)‖ = _
  rw [CoefficientCompletion.norm_ofPolynomial,dilate_norm _ (by positivity)]

/-- Radius seminorms are monotone in the radius. -/
theorem radiusNorm_mono (p : MultiPolynomial n ℂ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    radiusNorm r p ≤ radiusNorm s p := by
  apply Finset.sum_le_sum
  intro w hw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (norm_nonneg _)

/-- Natural radii dominate every fixed nonnegative real radius. -/
theorem integer_radii_cofinal (r : ℝ) (hr : 0 ≤ r) : ∃ k : ℕ,
    ∀ p : MultiPolynomial n ℂ, radiusNorm r p ≤ ‖radiusEmbedding k p‖ := by
  obtain ⟨k,hk⟩ := exists_nat_ge r
  refine ⟨k,fun p => ?_⟩
  rw [radiusEmbedding_norm]
  exact radiusNorm_mono p hr (by linarith)

/-- The joint embedding at all natural radii is injective. -/
theorem allRadiiEmbedding_injective : Function.Injective (allRadiiEmbedding (n := n)) := by
  intro p q hpq
  have he := congrArg (fun f : ℕ → CoefficientCompletion n => f 0) hpq
  rw [allRadiiEmbedding_apply,allRadiiEmbedding_apply] at he
  simp only [Nat.cast_zero,zero_add,dilate_one] at he
  exact UniformSpace.Completion.coe_injective (CoefficientAlgebra n) he

/-- The analytic free algebra is complete. -/
theorem analytic_complete : CompleteSpace (FreeAlgebra n) := by
  unfold FreeAlgebra algebra
  infer_instance

/-- Polynomials have dense range in the analytic free algebra. -/
theorem ofPolynomial_dense : DenseRange (ofPolynomial (n := n)) := by
  let S := (allRadiiEmbedding (n := n)).range
  have hd : DenseRange (Set.inclusion (StarSubalgebra.le_topologicalClosure S)) :=
    (denseRange_inclusion_iff _).mpr Set.Subset.rfl
  have he : Set.range (ofPolynomial (n := n)) =
      Set.range (Set.inclusion (StarSubalgebra.le_topologicalClosure S)) := by
    ext a
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨⟨allRadiiEmbedding p,⟨p,rfl⟩⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨q,hq⟩ := p.property
      exact ⟨q,Subtype.ext hq⟩
  change Dense (Set.range (ofPolynomial (n := n)))
  rw [he]
  exact hd

end PolyCounterexample.Analytic
