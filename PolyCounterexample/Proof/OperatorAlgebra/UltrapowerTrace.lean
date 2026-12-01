module

public import PolyCounterexample.Proof.OperatorAlgebra.TracialUltrapower
public import PolyCounterexample.Proof.OperatorAlgebra.HermitianTrace
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TracialUltrapower

open GroupModel Filter
open scoped Topology BoundedContinuousFunction
variable {G : Type*} [Group G] (U : Ultrafilter ℕ)

/-- Canonical traces of a bounded sequence have a limit along every ultrafilter. -/
theorem sequenceTrace_exists (s : BoundedSequence G) :
    ∃ z : ℂ, Tendsto (fun n => factorTrace (s n)) (U : Filter ℕ) (𝓝 z) := by
  have hb : (Ultrafilter.map (fun n => factorTrace (s n)) U : Filter ℂ) ≤
      𝓟 (Metric.closedBall 0 ‖s‖) := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n : ℕ in (U : Filter ℕ), factorTrace (s n) ∈ Metric.closedBall 0 ‖s‖
    apply Filter.Eventually.of_forall
    intro n
    change dist (factorTrace (s n)) 0 ≤ ‖s‖
    rw [dist_zero_right]
    exact (factorTrace_norm_le (s n)).trans (s.norm_coe_le_norm n)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) ‖s‖).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => factorTrace (s n)) U) hb
  exact ⟨z,hz⟩

/-- The chosen ultralimit of the canonical traces of a bounded sequence. -/
def sequenceTrace (s : BoundedSequence G) : ℂ := (sequenceTrace_exists U s).choose

/-- Canonical traces converge to their chosen sequence trace along the ultrafilter. -/
theorem sequenceTrace_tendsto (s : BoundedSequence G) :
    Tendsto (fun n => factorTrace (s n)) (U : Filter ℕ) (𝓝 (sequenceTrace U s)) :=
  (sequenceTrace_exists U s).choose_spec

/-- Sequence trace is additive. -/
theorem sequenceTrace_add (s t : BoundedSequence G) :
    sequenceTrace U (s+t) = sequenceTrace U s+sequenceTrace U t := by
  apply tendsto_nhds_unique (sequenceTrace_tendsto U (s+t))
  simpa only [BoundedContinuousFunction.add_apply,map_add] using
    (sequenceTrace_tendsto U s).add (sequenceTrace_tendsto U t)

/-- Sequence trace commutes with complex scalar multiplication. -/
theorem sequenceTrace_smul (c : ℂ) (s : BoundedSequence G) :
    sequenceTrace U (c • s) = c • sequenceTrace U s := by
  apply tendsto_nhds_unique (sequenceTrace_tendsto U (c • s))
  simpa only [BoundedContinuousFunction.smul_apply,map_smul] using (sequenceTrace_tendsto U s).const_smul c

/-- Sequence trace packaged as a complex-linear map on bounded sequences. -/
def sequenceTraceLinear : BoundedSequence G →ₗ[ℂ] ℂ where
  toFun := sequenceTrace U
  map_add' := sequenceTrace_add U
  map_smul' := sequenceTrace_smul U

/-- Every trace-null sequence has zero sequence trace. -/
theorem null_sequenceTrace {s : BoundedSequence G} (hs : NullSequence U s) : sequenceTrace U s = 0 := by
  apply tendsto_nhds_unique (sequenceTrace_tendsto U s)
  exact squeeze_zero_norm (fun n => factorTrace_norm_le_twoNorm (s n)) hs

/-- Sequence trace respects equality modulo trace-null sequences. -/
theorem sequenceTrace_congr (s t : BoundedSequence G) (h : traceCongruence U s t) :
    sequenceTrace U s = sequenceTrace U t := by
  have hz := null_sequenceTrace U h
  change sequenceTraceLinear U (s-t) = 0 at hz
  rw [map_sub,sub_eq_zero] at hz
  exact hz

/-- The ultralimit of the canonical traces descends to the trace quotient. -/
def trace : (traceCongruence (G := G) U).Quotient →ₗ[ℂ] ℂ where
  toFun := Quotient.lift (sequenceTrace U) (sequenceTrace_congr U)
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with | h s =>
      induction y using Quotient.inductionOn with | h t =>
        exact sequenceTrace_add U s t
  map_smul' := by
    intro c x
    induction x using Quotient.inductionOn with | h s =>
      exact sequenceTrace_smul U c s

/-- The quotient trace of a represented sequence is its sequence trace. -/
theorem trace_quotientMap (s : BoundedSequence G) :
    trace U (quotientMap (G := G) U s) = sequenceTrace U s := rfl

/-- Canonical traces of a bounded sequence converge to the trace of its quotient image. -/
theorem trace_quotientMap_tendsto (s : BoundedSequence G) :
    Tendsto (fun n => factorTrace (s n)) (U : Filter ℕ) (𝓝 (trace U (quotientMap (G := G) U s))) :=
  sequenceTrace_tendsto U s

end PolyCounterexample.TracialUltrapower
