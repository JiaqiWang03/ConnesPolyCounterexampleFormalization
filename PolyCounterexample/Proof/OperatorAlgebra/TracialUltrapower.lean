module

public import PolyCounterexample.Proof.OperatorAlgebra.GroupTracialNorm
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TracialUltrapower

open GroupModel Filter
open scoped Topology BoundedContinuousFunction
variable (G : Type*) [Group G]

/-- The C-star algebra of all uniformly norm-bounded sequences in the
concrete group von Neumann algebra. The index space has discrete topology. -/
abbrev BoundedSequence := ℕ →ᵇ FactorAlgebra G

variable {G} (U : Ultrafilter ℕ)

/-- A bounded sequence is trace-null when its trace two-norms tend to zero along the ultrafilter. -/
def NullSequence (s : BoundedSequence G) : Prop :=
  Tendsto (fun n => factorTwoNorm (s n)) (U : Filter ℕ) (𝓝 0)

/-- The zero sequence is trace-null. -/
theorem null_zero : NullSequence U (0 : BoundedSequence G) := by
  simp only [NullSequence,BoundedContinuousFunction.coe_zero,Pi.zero_apply,factorTwoNorm_zero]
  exact tendsto_const_nhds

/-- Trace-null sequences are closed under addition. -/
theorem null_add {s t : BoundedSequence G} (hs : NullSequence U s) (ht : NullSequence U t) :
    NullSequence U (s+t) := by
  apply squeeze_zero (fun n => factorTwoNorm_nonneg ((s+t) n))
    (fun n => factorTwoNorm_add (s n) (t n))
  simpa only [zero_add] using hs.add ht

/-- The negation of a trace-null sequence is trace-null. -/
theorem null_neg {s : BoundedSequence G} (hs : NullSequence U s) : NullSequence U (-s) := by
  simpa only [NullSequence,BoundedContinuousFunction.neg_apply,factorTwoNorm_neg] using hs

/-- Trace-null sequences are absorbed by multiplication on the left by a bounded sequence. -/
theorem null_mul_left (s : BoundedSequence G) {t : BoundedSequence G} (ht : NullSequence U t) :
    NullSequence U (s*t) := by
  apply squeeze_zero (fun n => factorTwoNorm_nonneg ((s*t) n))
    (fun n => (factorTwoNorm_mul_left (s n) (t n)).trans
      (mul_le_mul_of_nonneg_right (s.norm_coe_le_norm n) (factorTwoNorm_nonneg _)))
  simpa only [mul_zero] using ht.const_mul ‖s‖

/-- Trace-null sequences are absorbed by multiplication on the right by a bounded sequence. -/
theorem null_mul_right {s : BoundedSequence G} (hs : NullSequence U s) (t : BoundedSequence G) :
    NullSequence U (s*t) := by
  apply squeeze_zero (fun n => factorTwoNorm_nonneg ((s*t) n))
    (fun n => (factorTwoNorm_mul_right (s n) (t n)).trans
      (mul_le_mul_of_nonneg_right (t.norm_coe_le_norm n) (factorTwoNorm_nonneg _)))
  simpa only [mul_zero] using hs.const_mul ‖t‖

/-- The adjoint of a trace-null sequence is trace-null. -/
theorem null_star {s : BoundedSequence G} (hs : NullSequence U s) : NullSequence U (star s) := by
  simpa only [NullSequence,BoundedContinuousFunction.star_apply,factorTwoNorm_star] using hs

/-- The two-sided star ideal of sequences tending to zero in the trace two-norm. -/
def nullIdeal : TwoSidedIdeal (BoundedSequence G) :=
  TwoSidedIdeal.mk' {s | NullSequence U s} (null_zero U)
    (fun hs ht => null_add U hs ht) (fun hs => null_neg U hs)
    (fun {_ _} ht => null_mul_left U _ ht) (fun {_ _} hs => null_mul_right U hs _)

/-- Equality modulo trace-null sequences as a ring congruence. -/
def traceCongruence : RingCon (BoundedSequence G) := (nullIdeal U).ringCon

/-- Two sequences are trace-congruent exactly when their difference is trace-null. -/
theorem traceCongruence_iff (s t : BoundedSequence G) :
    traceCongruence U s t ↔ NullSequence U (s-t) := Iff.rfl

/-- Trace congruence is preserved by the involution. -/
theorem traceCongruence_star (s t : BoundedSequence G) (h : traceCongruence U s t) :
    traceCongruence U (star s) (star t) := by
  change NullSequence U (star s-star t)
  rw [← star_sub]
  exact null_star U h

/-- The actual algebraic tracial ultrapower: bounded sequences modulo the
trace-null ideal. Its multiplication and involution descend from sequences. -/
abbrev Algebra := (traceCongruence (G := G) U).Quotient

/-- The complex module structure on the trace quotient. -/
instance quotientModule : Module ℂ (Algebra (G := G) U) :=
  @_root_.Algebra.toModule ℂ (traceCongruence (G := G) U).Quotient inferInstance
    (inferInstance : Ring (traceCongruence (G := G) U).Quotient).toSemiring inferInstance

/-- The involution induced on the trace quotient. -/
instance quotientStar : Star (Algebra (G := G) U) :=
  ⟨Quotient.map star (traceCongruence_star U)⟩

/-- The quotient involution satisfies the star-ring laws. -/
instance quotientStarRing : StarRing (Algebra (G := G) U) where
  star_involutive := by
    intro x
    induction x using Quotient.inductionOn with | h s =>
      change Quotient.mk _ (star (star s)) = Quotient.mk _ s
      rw [star_star]
  star_mul := by
    intro x y
    induction x using Quotient.inductionOn with | h s =>
      induction y using Quotient.inductionOn with | h t =>
        change Quotient.mk _ (star (s*t)) = Quotient.mk _ (star t*star s)
        exact congrArg (Quotient.mk _) (star_mul s t)
  star_add := by
    intro x y
    induction x using Quotient.inductionOn with | h s =>
      induction y using Quotient.inductionOn with | h t =>
        change Quotient.mk _ (star (s+t)) = Quotient.mk _ (star s+star t)
        rw [star_add]

/-- The canonical star-algebra homomorphism from bounded sequences to the trace quotient. -/
def quotientMap : BoundedSequence G →⋆ₐ[ℂ] Algebra (G := G) U where
  __ := (traceCongruence (G := G) U).mkₐ ℂ
  map_star' _ := rfl

/-- Every element of the trace quotient is represented by a bounded sequence. -/
theorem quotientMap_surjective : Function.Surjective (quotientMap (G := G) U) :=
  (traceCongruence (G := G) U).mkₐ_surjective

/-- Two bounded sequences have equal quotient images exactly when their difference is trace-null. -/
theorem quotientMap_eq_iff (s t : BoundedSequence G) :
    quotientMap (G := G) U s = quotientMap (G := G) U t ↔ NullSequence U (s-t) := Quotient.eq''

end PolyCounterexample.TracialUltrapower
