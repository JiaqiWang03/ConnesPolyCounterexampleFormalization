module

public import PolyCounterexample.Proof.Spectral.SymmetricConjugation
public import PolyCounterexample.Proof.Spectral.FiniteSubgroupCoefficients
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair.GroupData

/-- Parametrize the scalar subgroup by residue classes modulo five. -/
def scalarSubgroupEquiv (r : ℕ) : ZMod 5 ≃ scalarSubgroup r where
  toFun a := ⟨scalarRoot a, scalarRoot_mem a⟩
  invFun g := g.val.scalar
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    have hv := g.property.1
    have hc := g.property.2
    ext i <;> simp [scalarRoot, hv, hc]

/-- Parametrize the vector subgroup by residue-valued coordinates. -/
def vectorSubgroupEquiv (r : ℕ) : (Fin r → ZMod 5) ≃ vectorSubgroup r where
  toFun a := ⟨vectorRoot a, vectorRoot_mem a⟩
  invFun g := g.val.vector
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    have hs := g.property.1
    have hc := g.property.2
    ext i <;> simp [vectorRoot, hs, hc]

def oneCoordinateEquiv : ZMod 5 ≃ (Fin 1 → ZMod 5) where
  toFun a := fun _ => a
  invFun b := b 0
  left_inv _ := rfl
  right_inv b := by funext i; have he : i = 0 := Subsingleton.elim _ _; rw [he]

end PolyCounterexample.FinitePair.GroupData

namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

theorem subgroupLinearAverage_reindex {G H α : Type*} [Group G] [Fintype G] [DecidableEq G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [Fintype α]
    (φ : G → H →L[ℂ] H) (K : Subgroup G) (e : α ≃ K) :
    subgroupLinearAverage φ K = (Fintype.card α : ℂ)⁻¹ • ∑ a, φ (e a : G) := by
  letI := Fintype.ofFinite K
  change (Nat.card K : ℂ)⁻¹ • (∑ g : K, φ (g : G)) = _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e]
  congr 1
  exact (Equiv.sum_comp e (fun g : K => φ (g : G))).symm

end PolyCounterexample.FiniteRegular

namespace PolyCounterexample.Spectral

open Certificate Certificate.InvariantLength FinitePair FinitePair.GroupData FiniteRegular ThomGame.Analysis
open scoped BigOperators

variable {d : ℕ} [NeZero d]

/-- Average conjugation by a unitary and its inverse. -/
def symmetricUnitaryOperator (U : UnitaryMatrix d) : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  halfSum (conjugationOperator U) (conjugationOperator U⁻¹)

/-- The uniform average of symmetric unitary conjugations over a finite index type. -/
def uniformConjugationAverage {α : Type*} [Fintype α] (U : α → UnitaryMatrix d) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  (Fintype.card α : ℂ)⁻¹ • ∑ a, symmetricUnitaryOperator (U a)

theorem uniformConjugationAverage_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (U : β → UnitaryMatrix d) :
    uniformConjugationAverage U = uniformConjugationAverage (fun a => U (e a)) := by
  unfold uniformConjugationAverage
  rw [Fintype.card_congr e]
  congr 1
  exact (Equiv.sum_comp e (fun b => symmetricUnitaryOperator (U b))).symm

set_option maxHeartbeats 800000 in
theorem subgroup_symmetricConjugation {r : ℕ} (V : Input r (UnitaryMatrix d))
    (K : Subgroup (GroupData r)) :
    subgroupLinearAverage (symmetricConjugation V) K =
      subgroupLinearAverage (fun g => symmetricUnitaryOperator (V.normalValue g)) K := by
  letI := Fintype.ofFinite K
  have hi := Equiv.sum_comp (Equiv.inv K)
    (fun g : K => conjugationOperator (V.normalValue (g : GroupData r))⁻¹)
  simp only [Equiv.inv_apply, Subgroup.coe_inv] at hi
  change (Nat.card K : ℂ)⁻¹ • (∑ g : K, symmetricConjugation V (g : GroupData r)) =
    (Nat.card K : ℂ)⁻¹ • (∑ g : K, symmetricUnitaryOperator (V.normalValue (g : GroupData r)))
  apply congrArg (fun T : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d =>
    (Nat.card K : ℂ)⁻¹ • T)
  simp only [symmetricConjugation, Input.representative, Bool.false_eq_true,
    Bool.true_eq, ↓reduceIte, symmetricUnitaryOperator, halfSum,
    ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [hi]

theorem normalValue_scalarRoot {r : ℕ} (V : Input r (UnitaryMatrix d)) (a : ZMod 5) :
    V.normalValue (scalarRoot a) = residuePower V.scalar a := by
  simp [Input.normalValue, scalarRoot, centralExponent, residueBlock, residuePower]

theorem normalValue_vectorRoot {r : ℕ} (V : Input r (UnitaryMatrix d)) (a : Fin r → ZMod 5) :
    V.normalValue (vectorRoot a) = residueBlock (List.finRange r) V.vector a := by
  simp [Input.normalValue, vectorRoot, centralExponent, residueBlock, residuePower]

theorem scalar_average_formula {r : ℕ} (V : Input r (UnitaryMatrix d)) :
    subgroupLinearAverage (symmetricConjugation V) (scalarSubgroup r) =
      uniformConjugationAverage (fun a : ZMod 5 => residuePower V.scalar a) := by
  rw [subgroup_symmetricConjugation, subgroupLinearAverage_reindex _ _ (scalarSubgroupEquiv r)]
  change (Fintype.card (ZMod 5) : ℂ)⁻¹ •
    (∑ a : ZMod 5, symmetricUnitaryOperator (V.normalValue (scalarRoot a))) = _
  simp only [uniformConjugationAverage, normalValue_scalarRoot]

theorem vector_average_formula {r : ℕ} (V : Input r (UnitaryMatrix d)) :
    subgroupLinearAverage (symmetricConjugation V) (vectorSubgroup r) =
      uniformConjugationAverage (fun a : Fin r → ZMod 5 => residueBlock (List.finRange r) V.vector a) := by
  rw [subgroup_symmetricConjugation, subgroupLinearAverage_reindex _ _ (vectorSubgroupEquiv r)]
  change (Fintype.card (Fin r → ZMod 5) : ℂ)⁻¹ •
    (∑ a : Fin r → ZMod 5, symmetricUnitaryOperator (V.normalValue (vectorRoot a))) = _
  simp only [uniformConjugationAverage, normalValue_vectorRoot]

/-- The scalar-subgroup average associated with the generator `x`. -/
def finiteXAverage (U : FiniteRelations.Generator → UnitaryMatrix d) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  uniformConjugationAverage (fun a : ZMod 5 => residuePower (U FiniteRelations.x) a)

/-- The scalar-subgroup average associated with the generator `y`. -/
def finiteYAverage (U : FiniteRelations.Generator → UnitaryMatrix d) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  uniformConjugationAverage (fun a : ZMod 5 => residuePower (U FiniteRelations.y) a)

/-- The three-coordinate vector-subgroup average associated with `z`. -/
def finiteZAverage (U : FiniteRelations.Generator → UnitaryMatrix d) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  uniformConjugationAverage (fun a : Fin 3 → ZMod 5 =>
    residueBlock (List.finRange 3) (fun i => U (FiniteRelations.z i)) a)

theorem scalarPair_first_average (U : FiniteRelations.Generator → UnitaryMatrix d) :
    subgroupLinearAverage (symmetricConjugation (FiniteRelations.scalarPairInput U)) (scalarSubgroup 1) =
      finiteXAverage U := scalar_average_formula _

theorem scalarPair_second_average (U : FiniteRelations.Generator → UnitaryMatrix d) :
    subgroupLinearAverage (symmetricConjugation (FiniteRelations.scalarPairInput U)) (vectorSubgroup 1) =
      finiteYAverage U := by
  rw [vector_average_formula, uniformConjugationAverage_reindex oneCoordinateEquiv]
  congr 1
  funext a
  simp [oneCoordinateEquiv, residueBlock, List.finRange_succ, FiniteRelations.scalarPairInput]

theorem vectorPair_first_average (U : FiniteRelations.Generator → UnitaryMatrix d) (useX : Bool) :
    subgroupLinearAverage (symmetricConjugation (FiniteRelations.vectorPairInput U useX)) (scalarSubgroup 3) =
      if useX then finiteXAverage U else finiteYAverage U := by
  cases useX <;> exact scalar_average_formula _

theorem vectorPair_second_average (U : FiniteRelations.Generator → UnitaryMatrix d) (useX : Bool) :
    subgroupLinearAverage (symmetricConjugation (FiniteRelations.vectorPairInput U useX)) (vectorSubgroup 3) =
      finiteZAverage U := vector_average_formula _

end PolyCounterexample.Spectral
