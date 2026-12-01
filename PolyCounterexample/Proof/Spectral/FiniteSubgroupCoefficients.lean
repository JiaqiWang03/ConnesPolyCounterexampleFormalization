module

public import PolyCounterexample.Proof.Spectral.PositiveFiniteTransfer
public import ThomGame.Analysis.FiniteSubgroupAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open ThomGame.Analysis
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The coefficient function of the group-algebra unit. -/
def unitCoefficient : G → ℂ := Pi.single 1 1

/-- The normalized indicator function of a finite subgroup. -/
def subgroupCoefficient (K : Subgroup G) : G → ℂ := by
  classical
  exact fun g => if g ∈ K then (Nat.card K : ℂ)⁻¹ else 0

/-- Average a family of operators over a subgroup. -/
def subgroupLinearAverage (φ : G → H →L[ℂ] H) (K : Subgroup G) : H →L[ℂ] H :=
  letI := Fintype.ofFinite K
  (Nat.card K : ℂ)⁻¹ • ∑ g : K, φ g

theorem linearExtension_add (φ : G → H →L[ℂ] H) (a b : G → ℂ) :
    linearExtension φ (a + b) = linearExtension φ a + linearExtension φ b := by
  simp [linearExtension, add_smul, Finset.sum_add_distrib]

theorem linearExtension_sub (φ : G → H →L[ℂ] H) (a b : G → ℂ) :
    linearExtension φ (a - b) = linearExtension φ a - linearExtension φ b := by
  simp [linearExtension, sub_smul, Finset.sum_sub_distrib]

theorem linearExtension_smul (φ : G → H →L[ℂ] H) (c : ℂ) (a : G → ℂ) :
    linearExtension φ (c • a) = c • linearExtension φ a := by
  simp [linearExtension, smul_smul, Finset.smul_sum]

@[simp] theorem linearExtension_unit (φ : G → H →L[ℂ] H) :
    linearExtension φ unitCoefficient = φ 1 := by
  classical
  simp [linearExtension, unitCoefficient, Pi.single_apply]

theorem sum_subgroup_ite {A : Type*} [AddCommMonoid A] (K : Subgroup G)
    [Fintype K] (f : G → A) : (∑ g : G, if g ∈ K then f g else 0) = ∑ g : K, f g := by
  classical
  have he := Finset.sum_subtype (p := fun g : G => g ∈ K) (F := inferInstance) (Finset.univ.filter (fun g : G => g ∈ K))
    (by intro g; simp) f
  simpa only [Finset.sum_filter] using he

theorem linearExtension_subgroup (φ : G → H →L[ℂ] H) (K : Subgroup G) :
    linearExtension φ (subgroupCoefficient K) = subgroupLinearAverage φ K := by
  classical
  letI := Fintype.ofFinite K
  simp only [linearExtension, subgroupCoefficient, ite_smul, zero_smul,
    subgroupLinearAverage, Finset.smul_sum]
  exact sum_subgroup_ite K (fun g => (Nat.card K : ℂ)⁻¹ • φ g)

theorem subgroupCoefficient_norm_sum (K : Subgroup G) :
    (∑ g, ‖subgroupCoefficient K g‖) = 1 := by
  classical
  letI := Fintype.ofFinite K
  have he := sum_subgroup_ite K (fun _ : G => ‖(Nat.card K : ℂ)⁻¹‖)
  simp only [subgroupCoefficient, apply_ite norm, norm_zero]
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_inv, Complex.norm_natCast,
    Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0))

@[simp] theorem unitCoefficient_norm_sum : (∑ g : G, ‖unitCoefficient g‖) = 1 := by
  classical
  simp [unitCoefficient, Pi.single_apply, apply_ite norm]

theorem convolution_unit : convolution (unitCoefficient : G → ℂ) = 1 := by
  have he := linearExtension_unit (leftOperator (G := G))
  change convolution unitCoefficient = leftOperator 1 at he
  rw [he]
  ext v g
  simp

theorem convolution_subgroup (K : Subgroup G) :
    convolution (subgroupCoefficient K) = finiteSubgroupAverage (representation (G := G)) K := by
  have he := linearExtension_subgroup (leftOperator (G := G)) K
  change convolution (subgroupCoefficient K) = subgroupLinearAverage leftOperator K at he
  rw [he]
  letI := Fintype.ofFinite K
  change (Nat.card K : ℂ)⁻¹ • ∑ g : K, leftOperator (g : G) =
    (Fintype.card K : ℂ)⁻¹ • ∑ g : K, (representation (G := G) (g : G) : Space G →L[ℂ] Space G)
  rw [Nat.card_eq_fintype_card]
  rfl

theorem subgroupCoefficient_idempotent (K : Subgroup G) :
    coefficientProduct (subgroupCoefficient K) (subgroupCoefficient K) = subgroupCoefficient K := by
  apply convolution_injective
  rw [← convolution_product, convolution_subgroup]
  exact (finiteSubgroupAverage_isStarProjection (representation (G := G)) K).isIdempotentElem

theorem subgroupCoefficient_star (K : Subgroup G) :
    coefficientStar (subgroupCoefficient K) = subgroupCoefficient K := by
  apply convolution_injective
  rw [← convolution_star, convolution_subgroup]
  exact (finiteSubgroupAverage_isStarProjection (representation (G := G)) K).isSelfAdjoint.star_eq

end PolyCounterexample.FiniteRegular
