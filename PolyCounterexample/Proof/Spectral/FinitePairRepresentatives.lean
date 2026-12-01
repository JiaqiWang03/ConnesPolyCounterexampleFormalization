module

public import PolyCounterexample.Proof.Spectral.FinitePairMultiplication
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair.Input

open Certificate

variable {r : ℕ} {G : Type*} [Group G]

/-- The two representatives used to enforce exact compatibility with adjoints. -/
def representative (V : Input r G) (g : GroupData r) (b : Bool) : G :=
  if b then (V.normalValue g⁻¹)⁻¹ else V.normalValue g

theorem representative_inverse (V : Input r G) (g : GroupData r) (b : Bool) :
    V.representative g⁻¹ b = (V.representative g (!b))⁻¹ := by
  cases b <;> simp [representative]

theorem representative_close (V : Input r G) (L : InvariantLength G) (δ : ℝ)
    (hδ : 0 ≤ δ) (hV : V.Defects L δ) (hr : r ≤ 3) (g : GroupData r) (b : Bool) :
    L.dist (V.representative g b) (V.normalValue g) ≤ 2048 * δ := by
  cases b
  · simpa only [representative, Bool.false_eq_true, ↓reduceIte, InvariantLength.dist_self]
      using (show 0 ≤ 2048 * δ by positivity)
  · have he := V.normalValue_multiplication_le L δ hδ hV hr g g⁻¹
    rw [mul_inv_cancel, normalValue_one, InvariantLength.dist_one_right] at he
    change L.value ((V.normalValue g⁻¹)⁻¹ * (V.normalValue g)⁻¹) ≤ 2048 * δ
    rwa [← mul_inv_rev, L.inv]

/-- Bound the product error of two adjoint-compatible representatives. -/
theorem representative_product_close (V : Input r G) (L : InvariantLength G) (δ : ℝ)
    (hδ : 0 ≤ δ) (hV : V.Defects L δ) (hr : r ≤ 3) (g h : GroupData r) (b c : Bool) :
    L.dist (V.representative g b * V.representative h c) (V.normalValue (g * h)) ≤ 6144 * δ := by
  have hg := V.representative_close L δ hδ hV hr g b
  have hh := V.representative_close L δ hδ hV hr h c
  have hm := V.normalValue_multiplication_le L δ hδ hV hr g h
  have he := (L.dist_triangle _ _ _).trans
    (add_le_add ((L.dist_mul_mul _ _ _ _).trans (add_le_add hg hh)) hm)
  exact he.trans (by ring_nf; rfl)

end PolyCounterexample.FinitePair.Input

namespace PolyCounterexample.FiniteRelations

open Certificate ThomGame.Analysis FinitePair

theorem vectorPair_multiplication {n : ℕ} (U : Generator → UnitaryMatrix n)
    (ε : ℝ) (hε : 0 ≤ ε) (h : Defects U ε) (useX : Bool) (g k : GroupData 3) :
    unitaryDist ((vectorPairInput U useX).normalValue g * (vectorPairInput U useX).normalValue k)
      ((vectorPairInput U useX).normalValue (g * k)) ≤ 34816 * ε := by
  rw [unitaryDist_eq_length]
  have he := (vectorPairInput U useX).normalValue_multiplication_le (matrixInvariantLength n)
    (17 * ε) (by positivity) (vectorPairInput_defects U ε h hε useX) (by decide) g k
  exact he.trans (by ring_nf; rfl)

theorem scalarPair_multiplication {n : ℕ} (U : Generator → UnitaryMatrix n)
    (ε : ℝ) (hε : 0 ≤ ε) (h : Defects U ε) (g k : GroupData 1) :
    unitaryDist ((scalarPairInput U).normalValue g * (scalarPairInput U).normalValue k)
      ((scalarPairInput U).normalValue (g * k)) ≤ 34816 * ε := by
  rw [unitaryDist_eq_length]
  have he := (scalarPairInput U).normalValue_multiplication_le (matrixInvariantLength n)
    (17 * ε) (by positivity) (scalarPairInput_defects U ε h hε) (by decide) g k
  exact he.trans (by ring_nf; rfl)

end PolyCounterexample.FiniteRelations
