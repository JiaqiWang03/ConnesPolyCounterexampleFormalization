module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open scoped Topology MatrixOrder
open Filter Matrix
variable {n : ℕ}

/-- Extends a real vector by a constant affine coordinate indexed by `none`. -/
def affineCoordinates (x : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some i => x i

/-- Computes the quadratic value associated with a Gram matrix and a vector. -/
def gramValue {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, y i*G i j*y j

/-- Scaling a vector scales its Gram value quadratically. -/
theorem gramValue_scale {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (y : ι → ℝ) (t : ℝ) :
    gramValue G (fun i => t*y i) = t^2*gramValue G y := by
  unfold gramValue
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Gram value is continuous in its vector argument. -/
theorem gramValue_continuous {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) : Continuous (gramValue G) := by
  unfold gramValue
  fun_prop

/-- Nonnegativity on the affine hyperplane with first coordinate one extends
to the homogenized quadratic form, including the hyperplane at zero. -/
theorem affine_gram_nonnegative (G : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (h : ∀ x : Fin n → ℝ, 0 ≤ gramValue G (affineCoordinates x)) :
    ∀ y : Option (Fin n) → ℝ, 0 ≤ gramValue G y := by
  have hn (y : Option (Fin n) → ℝ) (hy : y none ≠ 0) : 0 ≤ gramValue G y := by
    let x : Fin n → ℝ := fun i => y (some i)/y none
    have he : y = fun i => y none*affineCoordinates x i := by
      funext i
      cases i with
      | none => simp [affineCoordinates]
      | some i => dsimp [affineCoordinates,x]; field_simp
    rw [he,gramValue_scale]
    exact mul_nonneg (sq_nonneg _) (h x)
  intro y
  by_cases hy : y none ≠ 0
  · exact hn y hy
  have hy0 : y none = 0 := not_ne_iff.mp hy
  let v (t : ℝ) : Option (Fin n) → ℝ := fun i => match i with
    | none => t
    | some j => y (some j)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    cases i <;> fun_prop
  have he : v 0 = y := by funext i; cases i <;> simp [v,hy0]
  have hl : Tendsto (fun t => gramValue G (v t)) (𝓝[>] (0:ℝ)) (𝓝 (gramValue G y)) := by
    rw [← he]
    exact ((gramValue_continuous G).comp hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hn (v t) (ne_of_gt ht)

/-- The Gram matrix of affine coordinate vectors is positive semidefinite. -/
theorem affine_gram_posSemidef (G : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (hs : G.IsHermitian) (h : ∀ x : Fin n → ℝ, 0 ≤ gramValue G (affineCoordinates x)) : G.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro y
  simpa only [gramValue,dotProduct,Matrix.mulVec,Finset.mul_sum,star_trivial,mul_assoc] using
    affine_gram_nonnegative G h y

/-- The real Gram square root supplies real linear forms, with no external
sum-of-squares theorem assumed. -/
theorem positive_gram_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) : ∃ B : Matrix ι ι ℝ, B.transpose*B = G := by
  refine ⟨CFC.sqrt G, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt G) := CFC.sqrt_nonneg G |>.isSelfAdjoint
  have he : (CFC.sqrt G).transpose = CFC.sqrt G := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hs.star_eq
  rw [he,← pow_two,CFC.sq_sqrt G hG.nonneg]

end PolyCounterexample
