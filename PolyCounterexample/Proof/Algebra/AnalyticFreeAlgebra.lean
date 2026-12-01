module

public import PolyCounterexample.Proof.Algebra.CoefficientCompletion
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
public import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

namespace Analytic

variable {n : ℕ}

local instance : StarModule ℂ (MultiPolynomial n ℂ) where
  star_smul := multiStar_smul

/-- Dilation of every free generator by a real radius. -/
def dilate (r : ℝ) : MultiPolynomial n ℂ →ₐ[ℂ] MultiPolynomial n ℂ :=
  multiEval (fun i => (r:ℂ) • multiVariable i)

/-- Dilation commutes with the polynomial star operation. -/
theorem dilate_star (r : ℝ) (p : MultiPolynomial n ℂ) : dilate r (star p) = star (dilate r p) := by
  apply multiEval_star
  intro i
  rw [multiStar_smul,star_multiVariable]
  simp

/-- The free-monoid lift of polynomial variables is the corresponding word monomial. -/
theorem lift_variables (w : MultiWord n) :
    FreeMonoid.lift (fun i => multiVariable (R := ℂ) i) w = MonoidAlgebra.single w 1 := by
  have he : FreeMonoid.lift (fun i => multiVariable (R := ℂ) i) = MonoidAlgebra.of ℂ (MultiWord n) :=
    FreeMonoid.hom_eq (fun _ => rfl)
  exact congrArg (fun f : MultiWord n →* MultiPolynomial n ℂ => f w) he

/-- Dilation at radius one is the identity on polynomials. -/
theorem dilate_one (p : MultiPolynomial n ℂ) : dilate 1 p = p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    simp only [dilate,Complex.ofReal_one,one_smul,multiEval_single,lift_variables,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]

/-- Embeds polynomials into the coefficient completion at an integer radius. -/
def radiusEmbedding (k : ℕ) : MultiPolynomial n ℂ →⋆ₐ[ℂ] CoefficientCompletion n where
  __ := CoefficientCompletion.ofPolynomial.comp (dilate (k+1))
  map_star' p := by
    change CoefficientCompletion.ofPolynomial (dilate (k+1) (star p)) =
      star (CoefficientCompletion.ofPolynomial (dilate (k+1) p))
    rw [dilate_star,CoefficientCompletion.ofPolynomial_star]

/-- Embeds polynomials simultaneously into the completions at all natural radii. -/
def allRadiiEmbedding : MultiPolynomial n ℂ →⋆ₐ[ℂ] (ℕ → CoefficientCompletion n) where
  toFun p k := radiusEmbedding k p
  map_zero' := by funext k; exact map_zero _
  map_one' := by funext k; exact map_one _
  map_add' p q := by funext k; exact map_add _ p q
  map_mul' p q := by funext k; exact map_mul _ p q
  commutes' c := by funext k; exact (radiusEmbedding k).commutes c
  map_star' p := by funext k; exact map_star (radiusEmbedding k) p

/-- Completion in all integer-radius coefficient seminorms. These radii are
cofinal among the defining positive radii of the analytic free algebra. -/
def algebra (n : ℕ) : StarSubalgebra ℂ (ℕ → CoefficientCompletion n) :=
  (allRadiiEmbedding (n := n)).range.topologicalClosure

/-- Abbreviation for the analytic free star algebra. -/
abbrev FreeAlgebra (n : ℕ) := algebra n

/-- The canonical star-algebra embedding of polynomials into the free algebra. -/
def ofPolynomial : MultiPolynomial n ℂ →⋆ₐ[ℂ] FreeAlgebra n where
  toFun p := ⟨allRadiiEmbedding p,StarSubalgebra.le_topologicalClosure _ ⟨p,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero allRadiiEmbedding)
  map_one' := Subtype.ext (map_one allRadiiEmbedding)
  map_add' p q := Subtype.ext (map_add allRadiiEmbedding p q)
  map_mul' p q := Subtype.ext (map_mul allRadiiEmbedding p q)
  commutes' c := Subtype.ext (allRadiiEmbedding.commutes c)
  map_star' p := Subtype.ext (map_star allRadiiEmbedding p)

/-- Evaluates a free-algebra element at the unit radius. -/
def atUnitRadius : FreeAlgebra n →⋆ₐ[ℂ] CoefficientCompletion n where
  toFun p := p.val 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Evaluation at the unit radius is continuous on the free algebra. -/
theorem atUnitRadius_continuous : Continuous (atUnitRadius (n := n)) :=
  (continuous_apply 0).comp continuous_subtype_val

/-- Unit-radius evaluation is computed by the first component of the radii embedding. -/
@[simp] theorem atUnitRadius_apply (p : FreeAlgebra n) : atUnitRadius p = p.val 0 := rfl

/-- The underlying radii function of a polynomial is its joint radii embedding. -/
@[simp] theorem ofPolynomial_val (p : MultiPolynomial n ℂ) :
    (ofPolynomial p).val = allRadiiEmbedding p := rfl

/-- The joint radii embedding evaluates to the radius embedding at each natural index. -/
@[simp] theorem allRadiiEmbedding_apply (p : MultiPolynomial n ℂ) (k : ℕ) :
    allRadiiEmbedding p k = CoefficientCompletion.ofPolynomial (dilate (k+1) p) := rfl

/-- Unit-radius evaluation sends a polynomial to its coefficient completion. -/
@[simp] theorem atUnitRadius_ofPolynomial (p : MultiPolynomial n ℂ) :
    atUnitRadius (ofPolynomial p) = CoefficientCompletion.ofPolynomial p := by
  rw [atUnitRadius_apply,ofPolynomial_val,allRadiiEmbedding_apply]
  simp only [Nat.cast_zero,zero_add,dilate_one]

end Analytic

end PolyCounterexample
