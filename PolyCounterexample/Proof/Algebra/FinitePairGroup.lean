module

public import PolyCounterexample.Spec.FinitePairGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.FinitePair.GroupData

variable {r : ℕ}

/-- Every finite-pair group element has a scalar-vector normal form. -/
theorem normal_form (g : GroupData r) :
    g = scalarRoot g.scalar * vectorRoot g.vector *
      centralRoot (fun i => g.central i - g.scalar * g.vector i) := by
  ext i <;> simp [scalarRoot, vectorRoot, centralRoot]

/-- Computes commutators in the finite-pair group. -/
theorem commutator_formula (g h : GroupData r) :
    g * h * g⁻¹ * h⁻¹ =
      centralRoot (fun i => g.scalar * h.vector i - h.scalar * g.vector i) := by
  ext i <;> simp [centralRoot] <;> ring

/-- The central root commutes with every group element. -/
theorem centralRoot_commutes (c : Fin r → ZMod 5) (g : GroupData r) :
    Commute (centralRoot c) g := by
  change centralRoot c * g = g * centralRoot c
  ext i <;> simp [centralRoot, add_comm]

/-- Every commutator in the finite-pair group is central. -/
theorem commutator_central (r : ℕ) : _root_.commutator (GroupData r) ≤ Subgroup.center (GroupData r) := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro g _ h _
  apply Subgroup.mem_center_iff.mpr
  intro k
  change k * (g * h * g⁻¹ * h⁻¹) = (g * h * g⁻¹ * h⁻¹) * k
  rw [commutator_formula]
  exact (centralRoot_commutes _ k).eq.symm

/-- Every finite-pair group element has fifth power equal to one. -/
theorem fifth_power (g : GroupData r) : g ^ 5 = 1 := by
  ext i <;> norm_num [pow_succ, pow_zero] <;> ring_nf <;>
    simp only [show (5 : ZMod 5) = 0 from by decide,
      show (10 : ZMod 5) = 0 from by decide, mul_zero, add_zero]

/-- The finite pair group has the stated cardinality. -/
theorem cardinality (r : ℕ) : Fintype.card (GroupData r) = 5 * (5 ^ r * 5 ^ r) := by
  let equiv : GroupData r ≃ ZMod 5 × (Fin r → ZMod 5) × (Fin r → ZMod 5) :=
    ⟨fun g => (g.scalar, g.vector, g.central), fun t => ⟨t.1, t.2.1, t.2.2⟩,
      fun g => by cases g; rfl, fun t => by rcases t with ⟨a, b, c⟩; rfl⟩
  rw [Fintype.card_congr equiv]
  simp [Fintype.card_prod, Fintype.card_fun]

/-- A scalar-vector commutator is computed by the stated vector formula. -/
theorem scalar_commutator_vector (a : ZMod 5) (b : Fin r → ZMod 5) :
    scalarRoot a * vectorRoot b * (scalarRoot a)⁻¹ * (vectorRoot b)⁻¹ =
      centralRoot (fun i => a * b i) := by
  rw [commutator_formula]
  simp [scalarRoot, vectorRoot]

/-- The finite pair group is a group of exponent five. -/
theorem isFiveGroup (r : ℕ) : IsPGroup 5 (GroupData r) := by
  apply isPGroup_iff_pow_pow_eq_one.mpr
  intro g
  exact ⟨1, by simpa using fifth_power g⟩

/-- The scalar diagonal subgroup in the finite pair model. -/
def scalarSubgroup (r : ℕ) : Subgroup (GroupData r) where
  carrier := {g | g.vector = 0 ∧ g.central = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    constructor
    · simp [hg.1, hh.1]
    · ext i
      simp [hg.2, hh.2, hh.1]
  inv_mem' := by
    intro g hg
    constructor
    · simp [hg.1]
    · ext i
      simp [hg.1, hg.2]

/-- The translation-vector subgroup in the finite pair model. -/
def vectorSubgroup (r : ℕ) : Subgroup (GroupData r) where
  carrier := {g | g.scalar = 0 ∧ g.central = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    constructor
    · simp [hg.1, hh.1]
    · ext i
      simp [hg.2, hh.2, hg.1]
  inv_mem' := by
    intro g hg
    constructor
    · simp [hg.1]
    · ext i
      simp [hg.1, hg.2]

/-- Every scalar root belongs to the scalar subgroup. -/
theorem scalarRoot_mem (a : ZMod 5) : scalarRoot a ∈ scalarSubgroup r := by
  exact ⟨rfl, rfl⟩

/-- Every vector root belongs to the vector subgroup. -/
theorem vectorRoot_mem (b : Fin r → ZMod 5) : vectorRoot b ∈ vectorSubgroup r := by
  exact ⟨rfl, rfl⟩

/-- Elements of the scalar subgroup commute with one another. -/
theorem scalarSubgroup_commutes :
    ∀ g ∈ scalarSubgroup r, ∀ h ∈ scalarSubgroup r, Commute g h := by
  intro g hg h hh
  change g * h = h * g
  obtain ⟨hgv, hgc⟩ := hg
  obtain ⟨hhv, hhc⟩ := hh
  ext i <;> simp [hgv, hgc, hhv, hhc, add_comm]

/-- Elements of the vector subgroup commute with one another. -/
theorem vectorSubgroup_commutes :
    ∀ g ∈ vectorSubgroup r, ∀ h ∈ vectorSubgroup r, Commute g h := by
  intro g hg h hh
  change g * h = h * g
  obtain ⟨hgs, hgc⟩ := hg
  obtain ⟨hhs, hhc⟩ := hh
  ext i <;> simp [hgs, hgc, hhs, hhc, add_comm]

/-- The designated elementary roots generate the finite pair group. -/
theorem roots_generate (r : ℕ) : scalarSubgroup r ⊔ vectorSubgroup r = ⊤ := by
  apply top_unique
  intro g _
  let S := scalarSubgroup r ⊔ vectorSubgroup r
  have ha (a : ZMod 5) : scalarRoot a ∈ S :=
    (show scalarSubgroup r ≤ S from le_sup_left) (scalarRoot_mem a)
  have hb (b : Fin r → ZMod 5) : vectorRoot b ∈ S :=
    (show vectorSubgroup r ≤ S from le_sup_right) (vectorRoot_mem b)
  have hc (c : Fin r → ZMod 5) : centralRoot c ∈ S := by
    have he : scalarRoot 1 * vectorRoot c * (scalarRoot 1)⁻¹ * (vectorRoot c)⁻¹ = centralRoot c := by
      simpa using scalar_commutator_vector 1 c
    rw [← he]
    exact S.mul_mem (S.mul_mem (S.mul_mem (ha 1) (hb c)) (S.inv_mem (ha 1))) (S.inv_mem (hb c))
  rw [normal_form g]
  exact S.mul_mem (S.mul_mem (ha _) (hb _)) (hc _)

end PolyCounterexample.FinitePair.GroupData
