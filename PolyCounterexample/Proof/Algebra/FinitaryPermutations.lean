module

public import PolyCounterexample.Proof.OperatorAlgebra.ICCFactor
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Set.Countable
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.HyperfiniteModel

/-- Permutations of the natural numbers that are eventually the identity. -/
def finitaryPermutations : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | ∃ n : ℕ, ∀ i, n ≤ i → σ i = i}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n,fun i hi => ?_⟩
    change σ (τ i) = i
    rw [hn i (le_trans (le_max_right _ _) hi),hm i (le_trans (le_max_left _ _) hi)]
  inv_mem' := by
    rintro σ ⟨n,hn⟩
    refine ⟨n,fun i hi => ?_⟩
    apply σ.injective
    change σ (σ.symm i) = σ i
    rw [Equiv.apply_symm_apply]
    exact (hn i hi).symm

/-- The group of finitary permutations of the natural numbers. -/
abbrev Group := finitaryPermutations

/-- The finite symmetric subgroup acting on the first n natural numbers. -/
def level (n : ℕ) : Subgroup Group where
  carrier := {σ | ∀ i, n ≤ i → (σ : Equiv.Perm ℕ) i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i hi
    change (σ : Equiv.Perm ℕ) ((τ : Equiv.Perm ℕ) i) = i
    rw [hτ i hi,hσ i hi]
  inv_mem' := by
    intro σ hσ i hi
    apply (σ : Equiv.Perm ℕ).injective
    change (σ : Equiv.Perm ℕ) ((σ : Equiv.Perm ℕ).symm i) = (σ : Equiv.Perm ℕ) i
    rw [Equiv.apply_symm_apply]
    exact (hσ i hi).symm

/-- A level-`n` permutation preserves the initial segment `Fin n`. -/
theorem level_preserves (n : ℕ) (σ : level n) (i : Fin n) :
    (σ.val : Equiv.Perm ℕ) i < n := by
  by_contra hn
  have hfix := σ.property _ (le_of_not_gt hn)
  have he : (σ.val : Equiv.Perm ℕ) i = i := (σ.val : Equiv.Perm ℕ).injective hfix
  rw [he] at hn
  exact hn i.isLt

/-- Restricts a level-`n` finitary permutation to `Fin n`. -/
def restrictLevel (n : ℕ) (σ : level n) : Fin n → Fin n :=
  fun i => ⟨(σ.val : Equiv.Perm ℕ) i,level_preserves n σ i⟩

/-- Restriction to `Fin n` is injective on level-`n` permutations. -/
theorem restrictLevel_injective (n : ℕ) : Function.Injective (restrictLevel n) := by
  intro σ τ he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun he ⟨i,hi⟩)
  · rw [σ.property i (le_of_not_gt hi),τ.property i (le_of_not_gt hi)]

instance level_finite (n : ℕ) : Finite (level n) := Finite.of_injective _ (restrictLevel_injective n)

/-- The finite symmetric levels are monotone. -/
theorem level_monotone : Monotone level := by
  intro m n hmn σ hσ i hi
  exact hσ i (hmn.trans hi)

/-- Every finitary permutation belongs to some finite level. -/
theorem exists_level (σ : Group) : ∃ n, σ ∈ level n := σ.property

instance group_countable : Countable Group := by
  let f (σ : Group) : Σ n, level n := ⟨(exists_level σ).choose,σ,(exists_level σ).choose_spec⟩
  have hf : Function.Injective f := by
    intro σ τ h
    have hv := congrArg (fun t : Σ n, level n => (t.2 : Group)) h
    exact hv
  exact hf.countable

/-- Every finite collection is contained in one explicitly finite subgroup. -/
theorem finite_subset_level (s : Finset Group) : ∃ n, ∀ σ ∈ s, σ ∈ level n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert σ s hσ ih =>
    obtain ⟨m,hm⟩ := exists_level σ
    obtain ⟨n,hn⟩ := ih
    refine ⟨max m n,?_⟩
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · exact level_monotone (le_max_left m n) hm
    · exact level_monotone (le_max_right m n) (hn τ hτ)

/-- A transposition of natural numbers viewed as a finitary permutation. -/
def swap (i j : ℕ) : Group :=
  ⟨Equiv.swap i j, max i j+1,by
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

/-- The underlying permutation of `swap` is the ordinary transposition. -/
@[simp] theorem swap_apply (i j k : ℕ) : ((swap i j : Group) : Equiv.Perm ℕ) k = Equiv.swap i j k := rfl

/-- Every nonidentity finitary permutation moves some natural number. -/
theorem nonidentity_moves (σ : Group) (hσ : σ ≠ 1) : ∃ i, (σ : Equiv.Perm ℕ) i ≠ i := by
  by_contra hn
  push Not at hn
  apply hσ
  apply Subtype.ext
  exact Equiv.ext hn

/-- A moved point can be moved to arbitrarily large targets by conjugation. -/
theorem group_icc : GroupModel.HasInfiniteConjugacyClasses Group := by
  intro σ hσ
  obtain ⟨i,hi⟩ := nonidentity_moves σ hσ
  let j := (σ : Equiv.Perm ℕ) i
  let c (n : ℕ) : Group := swap j (max i j+1+n)*σ*(swap j (max i j+1+n))⁻¹
  have hc (n : ℕ) : ((c n : Group) : Equiv.Perm ℕ) i = max i j+1+n := by
    change (Equiv.swap j (max i j+1+n)) ((σ : Equiv.Perm ℕ) ((Equiv.swap j (max i j+1+n))⁻¹ i)) = _
    rw [Equiv.swap_inv]
    have hji : i ≠ j := by exact Ne.symm hi
    rw [Equiv.swap_apply_of_ne_of_ne hji (by omega)]
    change Equiv.swap j (max i j+1+n) j = _
    simp
  have hinj : Function.Injective c := by
    intro n m h
    have he := congrArg (fun τ : Group => (τ : Equiv.Perm ℕ) i) h
    rw [hc,hc] at he
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  exact isConj_iff.mpr ⟨swap j (max i j+1+n),rfl⟩

end PolyCounterexample.HyperfiniteModel
