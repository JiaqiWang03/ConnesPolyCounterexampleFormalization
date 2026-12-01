module

public import PolyCounterexample.Proof.OperatorAlgebra.ICCFactor
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open Monoid.CoprodI

/-- Three nontrivial factors, with an infinite factor available away from any
chosen index, give infinite conjugacy classes by reduced normal forms. -/
theorem coprodI_icc {ι : Type*} (M : ι → Type*) [∀ i, Group (M i)]
    [∀ i, Nontrivial (M i)]
    (hthird : ∀ i j : ι, ∃ c, c ≠ i ∧ c ≠ j)
    (hinfinite : ∀ c : ι, ∃ d, d ≠ c ∧ Infinite (M d)) :
    HasInfiniteConjugacyClasses (Monoid.CoprodI M) := by
  classical
  intro g hg
  have hp : (Word.equiv (M := M) g).prod = g := Word.equiv.symm_apply_apply g
  have hn : Word.equiv (M := M) g ≠ Word.empty := by
    intro he
    rw [he, Word.prod_empty] at hp
    exact hg hp.symm
  obtain ⟨i,j,w,hw⟩ := NeWord.of_word (Word.equiv (M := M) g) hn
  have hwp : w.prod = g := by rw [NeWord.prod,hw]; exact hp
  obtain ⟨c,hci,hcj⟩ := hthird i j
  obtain ⟨a,ha⟩ := exists_ne (1 : M c)
  let v : NeWord M c c := NeWord.append
    (NeWord.append (NeWord.singleton a ha) hci w) hcj.symm
    (NeWord.singleton a⁻¹ (inv_ne_one.mpr ha))
  obtain ⟨d,hd,hdi⟩ := hinfinite c
  letI : Infinite (M d) := hdi
  have hs : Set.Infinite {b : M d | b ≠ 1} := by
    have he : (Set.univ : Set (M d)) \ {1} = {b : M d | b ≠ 1} := by ext; simp
    rw [← he]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 1)
  letI : Infinite {b : M d | b ≠ 1} := Set.infinite_coe_iff.mpr hs
  let cv (b : {b : M d | b ≠ 1}) : NeWord M d d :=
    NeWord.append (NeWord.append (NeWord.singleton b.val b.property) hd v) hd.symm
      (NeWord.singleton b.val⁻¹ (inv_ne_one.mpr b.property))
  have hi : Function.Injective (fun b => (cv b).prod) := by
    intro b₁ b₂ he
    have hw : (cv b₁).toWord = (cv b₂).toWord := Word.equiv.symm.injective he
    have hh := congrArg (fun u : Monoid.CoprodI.Word M => u.toList.head?) hw
    change (cv b₁).toList.head? = (cv b₂).toList.head? at hh
    simp only [NeWord.toList_head?,cv,NeWord.append_head,NeWord.singleton_head,
      Option.some.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hh
    exact Subtype.ext hh
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨b,rfl⟩
  apply isConj_iff.mpr
  refine ⟨of b.val * of a, ?_⟩
  simp only [cv,v,NeWord.append_prod,NeWord.prod_singleton,hwp,map_inv]
  group

/-- A three-factor normal-form model for G * F₂. -/
def FreeExtensionFactor (G : Type) : Option Bool → Type
  | none => G
  | some _ => FreeGroup Unit

instance freeExtensionFactorGroup (G : Type) [Group G] (i : Option Bool) :
    Group (FreeExtensionFactor G i) := by
  cases i <;> dsimp [FreeExtensionFactor] <;> infer_instance

instance freeExtensionFactorNontrivial (G : Type) [Nontrivial G] (i : Option Bool) :
    Nontrivial (FreeExtensionFactor G i) := by
  haveI : Infinite (FreeGroup Unit) :=
    Infinite.of_injective _ FreeGroup.freeGroupUnitEquivInt.symm.injective
  cases i <;> dsimp [FreeExtensionFactor] <;> infer_instance

/-- The free-product extension of a group by the two supplied factors. -/
abbrev FreeExtension (G : Type) [Group G] := Monoid.CoprodI (FreeExtensionFactor G)

/-- The canonical inclusion of the base group into its free extension. -/
def freeExtensionBase (G : Type) [Group G] : G →* FreeExtension G :=
  of (M := FreeExtensionFactor G) (i := none)

/-- The base-group inclusion into the free extension is injective. -/
theorem freeExtensionBase_injective (G : Type) [Group G] :
    Function.Injective (freeExtensionBase G) := of_injective (M := FreeExtensionFactor G) none

/-- The free extension has infinite nontrivial conjugacy classes. -/
theorem freeExtension_icc (G : Type) [Group G] [Nontrivial G] :
    HasInfiniteConjugacyClasses (FreeExtension G) := by
  apply coprodI_icc
  · intro i j
    rcases i with _ | ⟨_ | _⟩ <;> rcases j with _ | ⟨_ | _⟩ <;>
      first | exact ⟨none,by decide,by decide⟩
            | exact ⟨some false,by decide,by decide⟩
            | exact ⟨some true,by decide,by decide⟩
  · intro c
    have hi : Infinite (FreeGroup Unit) :=
      Infinite.of_injective _ FreeGroup.freeGroupUnitEquivInt.symm.injective
    rcases c with _ | ⟨_ | _⟩
    · exact ⟨some false,by decide,hi⟩
    · exact ⟨some true,by decide,hi⟩
    · exact ⟨some false,by decide,hi⟩

/-- The map from the normal-form model to the specified binary free product. -/
def freeExtensionToCoprod (G : Type) [Group G] :
    FreeExtension G →* Monoid.Coprod G (FreeGroup Bool) :=
  lift (fun i => match i with
    | none => Monoid.Coprod.inl
    | some b => Monoid.Coprod.inr.comp (FreeGroup.lift (fun _ : Unit => FreeGroup.of b)))

/-- The canonical homomorphism from the coproduct model to the free extension. -/
def coprodToFreeExtension (G : Type) [Group G] :
    Monoid.Coprod G (FreeGroup Bool) →* FreeExtension G :=
  Monoid.Coprod.lift (freeExtensionBase G)
    (FreeGroup.lift (fun b => of (M := FreeExtensionFactor G) (i := some b) (FreeGroup.of ())))

/-- The normal-form model is canonically G * F₂, fixing the copy of G. -/
def freeExtensionEquivCoprod (G : Type) [Group G] :
    FreeExtension G ≃* Monoid.Coprod G (FreeGroup Bool) := by
  apply MonoidHom.toMulEquiv (freeExtensionToCoprod G) (coprodToFreeExtension G)
  · apply Monoid.CoprodI.ext_hom
    intro i
    cases i with
    | none => ext g; rfl
    | some b =>
      apply FreeGroup.ext_hom
      intro u
      cases u
      rfl
  · apply Monoid.Coprod.hom_ext
    · ext g
      rfl
    · apply FreeGroup.ext_hom
      intro b
      rfl

/-- The coproduct equivalence commutes with the base-group inclusion. -/
theorem freeExtensionEquivCoprod_base (G : Type) [Group G] (g : G) :
    freeExtensionEquivCoprod G (freeExtensionBase G g) = Monoid.Coprod.inl g := rfl

/-- Infinite conjugacy classes transfer across multiplicative equivalences. -/
theorem icc_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : HasInfiniteConjugacyClasses G) : HasInfiniteConjugacyClasses H := by
  intro h hh
  have hne : e.symm h ≠ 1 := by intro he; apply hh; simpa using congrArg e he
  have hi := (hG (e.symm h) hne).image e.injective.injOn
  apply hi.mono
  rintro _ ⟨g,hg,rfl⟩
  simpa using e.toMonoidHom.map_isConj hg

/-- The coproduct with the free group on two generators has infinite nontrivial conjugacy classes.
The coproduct with the free group on two generators has infinite nontrivial conjugacy classes. -/
theorem coprod_freeTwo_icc (G : Type) [Group G] [Nontrivial G] :
    HasInfiniteConjugacyClasses (Monoid.Coprod G (FreeGroup Bool)) :=
  icc_of_mulEquiv (freeExtensionEquivCoprod G) (freeExtension_icc G)

end PolyCounterexample.GroupModel
