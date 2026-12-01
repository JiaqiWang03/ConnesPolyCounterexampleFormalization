module

public import PolyCounterexample.Proof.OperatorAlgebra.Hyperfiniteness
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
public import PolyCounterexample.Proof.Matrix.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open Filter GroupModel
open scoped Topology ComplexOrder

/-- The normalized trace of the zero matrix is zero. -/
theorem normalizedTrace_zero {d : ℕ} : normalizedTrace (0 : Mat d) = 0 := by
  change (d:ℂ)⁻¹*Matrix.trace (0 : Matrix (Fin d) (Fin d) ℂ) = 0
  simp

/-- Normalized matrix trace is compatible with complex scalar multiplication. -/
theorem normalizedTrace_smul {d : ℕ} (c : ℂ) (A : Mat d) :
    normalizedTrace (c • A) = c • normalizedTrace A := by
  simp only [normalizedTrace,Matrix.trace,Matrix.diag,CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.smul_apply,← Finset.smul_sum,mul_smul_comm]

/-- Algebra homomorphisms commute with evaluation of noncommutative polynomials. -/
theorem multiEval_map {N : ℕ} {A B : Type*} [Semiring A] [Semiring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (T : Fin N → A) (p : MultiPolynomial N ℂ) :
    f (multiEval T p) = multiEval (f ∘ T) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    simp only [multiEval,MonoidAlgebra.lift_single,map_smul]
    exact congrArg (fun a : B => c • a) (FreeMonoid.hom_map_lift f.toMonoidHom T w)

namespace HyperfiniteModel

local instance polynomialLevelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _

/-- Matrix approximants converge in normalized trace after evaluating any noncommutative polynomial. -/
theorem approximant_polynomial_tendsto {N : ℕ}
    (T : Fin N → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hmem : ∀ i, T i ∈ groupVonNeumann Group) (p : MultiPolynomial N ℂ) :
    Tendsto (fun n => normalizedTrace (multiEval (approximant n ∘ T) p)) atTop
      (𝓝 (regularTrace (multiEval T p))) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simpa only [map_zero,normalizedTrace_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  | add p q hp hq =>
    simp only [map_add,normalizedTrace_add]
    exact hp.add hq
  | single w c =>
    simp only [multiEval_single,normalizedTrace_smul,map_smul]
    have hw := approximant_word_tendsto T hmem w.toList
    simp only [FreeMonoid.lift_apply]
    exact hw.const_smul c

/-- Unrestricted matrix trace lower bounds transfer to the constructed
hyperfinite factor by its proved finite compression limits. -/
theorem polynomial_lower_bound {N : ℕ} (p : MultiPolynomial N ℂ) (r : ℝ)
    (hp : ∀ d : ℕ, 0 < d → ∀ X : Fin N → Mat d, (∀ i, IsSelfAdjoint (X i)) →
      r ≤ (normalizedTrace (multiEval X p)).re)
    (T : Fin N → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hmem : ∀ i, T i ∈ groupVonNeumann Group) (hsa : ∀ i, IsSelfAdjoint (T i)) :
    r ≤ (regularTrace (multiEval T p)).re := by
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (approximant_polynomial_tendsto T hmem p))
  exact Eventually.of_forall (fun n => hp _ Fintype.card_pos (approximant n ∘ T)
    (fun i => approximant_selfAdjoint n (T i) (hsa i)))

end HyperfiniteModel

end PolyCounterexample
