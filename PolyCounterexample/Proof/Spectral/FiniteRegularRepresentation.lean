module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The finite-dimensional `ℓ²` space on a group. -/
abbrev Space (G : Type*) := EuclideanSpace ℂ G

/-- Left translation as a linear isometry equivalence. -/
def left (g : G) : Space G ≃ₗᵢ[ℂ] Space G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)

/-- Right translation as a linear isometry equivalence. -/
def right (g : G) : Space G ≃ₗᵢ[ℂ] Space G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g)

@[simp] theorem left_apply (g : G) (v : Space G) (h : G) : (left g v) h = v (g⁻¹ * h) := rfl
@[simp] theorem right_apply (g : G) (v : Space G) (h : G) : (right g v) h = v (h * g⁻¹) := rfl

/-- The left regular representation on the group's `ℓ²` space. -/
def representation : G →* (Space G ≃ₗᵢ[ℂ] Space G) where
  toFun := left
  map_one' := by ext v h; simp
  map_mul' g h := by ext v k; simp [mul_inv_rev, mul_assoc]

/-- The standard basis vector supported at one group element. -/
def delta (g : G) : Space G := EuclideanSpace.single g 1

/-- Left translation as a continuous linear operator. -/
def leftOperator (g : G) : Space G →L[ℂ] Space G := (left g).toLinearIsometry.toContinuousLinearMap

/-- Right translation as a continuous linear operator. -/
def rightOperator (g : G) : Space G →L[ℂ] Space G := (right g).toLinearIsometry.toContinuousLinearMap

@[simp] theorem leftOperator_apply (g : G) (v : Space G) : leftOperator g v = left g v := rfl
@[simp] theorem rightOperator_apply (g : G) (v : Space G) : rightOperator g v = right g v := rfl

@[simp] theorem left_delta (g h : G) : left g (delta h) = delta (g * h) :=
  LinearIsometryEquiv.piLpCongrLeft_single (Equiv.mulLeft g) h 1

@[simp] theorem right_delta (g h : G) : right g (delta h) = delta (h * g) :=
  LinearIsometryEquiv.piLpCongrLeft_single (Equiv.mulRight g) h 1

theorem left_right_commute (g h : G) : Commute (leftOperator g) (rightOperator h) := by
  ext v k
  simp [mul_apply_eq_comp, mul_assoc]

/-- The left convolution operator associated with a coefficient function. -/
def convolution (a : G → ℂ) : Space G →L[ℂ] Space G := ∑ g, a g • leftOperator g

theorem sum_deltas (v : Space G) : (∑ g, v g • delta g) = v := by
  ext h
  simp [delta, Pi.single_apply]

theorem convolution_delta (a : G → ℂ) (h : G) :
    convolution a (delta h) = ∑ g, a g • delta (g * h) := by
  simp [convolution]

theorem convolution_delta_one (a : G → ℂ) :
    convolution a (delta 1) = (WithLp.toLp 2 a : Space G) := by
  rw [convolution_delta]
  simpa only [mul_one] using sum_deltas (WithLp.toLp 2 a : Space G)

theorem convolution_commutes_right (a : G → ℂ) (h : G) :
    Commute (convolution a) (rightOperator h) := by
  unfold convolution
  apply Commute.sum_left
  intro g _
  ext v k
  simp [mul_apply_eq_comp, mul_assoc]

/-- An operator commuting with all right translations is determined by its
column at the identity, hence is a finite group-algebra convolution operator. -/
theorem commuting_right_eq_convolution (T : Space G →L[ℂ] Space G)
    (hT : ∀ h, Commute T (rightOperator h)) :
    T = convolution (fun g => T (delta 1) g) := by
  have hd (h : G) : T (delta h) = convolution (fun g => T (delta 1) g) (delta h) := by
    have ht := congrArg (fun S : Space G →L[ℂ] Space G => S (delta 1)) (hT h).eq
    have hc := congrArg (fun S : Space G →L[ℂ] Space G => S (delta 1))
      (convolution_commutes_right (fun g => T (delta 1) g) h).eq
    simp only [mul_apply_eq_comp, rightOperator_apply, right_delta, one_mul] at ht hc
    rw [convolution_delta_one] at hc
    exact ht.trans hc.symm
  apply ContinuousLinearMap.ext
  intro v
  rw [← sum_deltas v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun w => v g • w) (hd g)

end PolyCounterexample.FiniteRegular
