module

public import PolyCounterexample.Proof.OperatorAlgebra.SubgroupFourier
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G] (H : Subgroup G) [Fintype H]

/-- The finite-subgroup Fourier approximation belongs to the group von Neumann algebra. -/
theorem subgroupFourier_mem (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    subgroupFourier H T ∈ groupVonNeumann G := by
  apply (groupVonNeumann G).sum_mem
  intro h _
  exact (groupVonNeumann G).smul_mem (leftRegular_mem _) _

/-- On the identity delta vector, Fourier approximation agrees with coordinate projection. -/
theorem subgroupFourier_delta (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    subgroupFourier H T (delta 1) = coordinateProjection H.subtype Subtype.coe_injective (T (delta 1)) := by
  classical
  erw [coordinateProjection_finite]
  simp only [subgroupFourier,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    leftRegular_delta,mul_one]
  apply Finset.sum_congr rfl
  intro h _
  exact (lp.single_smul (E := fun _ : G => ℂ) (𝕜 := ℂ) 2 (h : G) (T (delta 1) h) 1).symm.trans
    (by rw [smul_eq_mul,mul_one]; rfl)

end PolyCounterexample.GroupModel

namespace PolyCounterexample.HyperfiniteModel

open GroupModel Filter
open scoped Topology
local instance fourierLevelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _
local instance fourierLevelGroupDecEq : DecidableEq Group := Classical.decEq Group

/-- Fourier approximation by the finite subgroup at level `n`. -/
def fourierApproximation (T : GroupHilbert Group →L[ℂ] GroupHilbert Group) (n : ℕ) :=
  subgroupFourier (level n) T

/-- Fourier approximations converge on every delta vector for an operator in the group algebra. -/
theorem fourierApproximation_delta_strong (T : GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : T ∈ groupVonNeumann Group) (g : Group) :
    Tendsto (fun n => fourierApproximation T n (delta g)) atTop (𝓝 (T (delta g))) := by
  have h := (rightRegular g⁻¹).continuous.continuousAt.tendsto.comp
    (finiteProjection_strong (T (delta 1)))
  have he (n : ℕ) : fourierApproximation T n (delta g) =
      rightRegular g⁻¹ (finiteProjection n (T (delta 1))) := by
    unfold fourierApproximation
    rw [groupVonNeumann_delta (subgroupFourier_mem (level n) T) g]
    exact congrArg (rightRegular g⁻¹) (subgroupFourier_delta (level n) T)
  simp_rw [he]
  rw [groupVonNeumann_delta hT g]
  exact h

/-- The submodule of vectors on which Fourier approximation converges to a given operator. -/
def fourierLimitDomain (T : GroupHilbert Group →L[ℂ] GroupHilbert Group) :
    Submodule ℂ (GroupHilbert Group) where
  carrier := {v | Tendsto (fun n => fourierApproximation T n v) atTop (𝓝 (T v))}
  zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : GroupHilbert Group)) atTop (𝓝 0))
  add_mem' := by intro v w hv hw; simpa using hv.add hw
  smul_mem' := by intro c v hv; simpa using hv.const_smul c

/-- Finite-subgroup Fourier approximations converge strongly to the original operator. -/
theorem fourierApproximation_strong (T : GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : T ∈ groupVonNeumann Group) (v : GroupHilbert Group) :
    Tendsto (fun n => fourierApproximation T n v) atTop (𝓝 (T v)) := by
  have hequi : Equicontinuous (fun n v => fourierApproximation T n v) :=
    (LipschitzWith.uniformEquicontinuous _ ‖T‖₊ (fun n =>
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (subgroupFourier_norm_le (level n) T hT))).equicontinuous
  have hclosed := hequi.isClosed_setOfPred_tendsto (l := atTop) T.continuous
  apply hclosed.mem_of_tendsto (finiteProjection_strong v)
  apply Eventually.of_forall
  intro n
  change finiteProjection n v ∈ fourierLimitDomain T
  rw [finiteProjection_sum]
  apply (fourierLimitDomain T).sum_mem
  intro g _
  have hg : delta g ∈ fourierLimitDomain T := fourierApproximation_delta_strong T hT g
  have hs := (fourierLimitDomain T).smul_mem (v g) hg
  convert hs using 1
  symm
  exact (lp.single_smul (E := fun _ : Group => ℂ) (𝕜 := ℂ) 2 g (v g) 1).symm.trans
    (by rw [smul_eq_mul,mul_one])

end PolyCounterexample.HyperfiniteModel
