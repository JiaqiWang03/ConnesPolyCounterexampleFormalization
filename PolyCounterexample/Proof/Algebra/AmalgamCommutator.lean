module

public import Mathlib.GroupTheory.PushoutI
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

section Amalgam
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {H : Type*} [Group H]
  (φ : ∀ i, H →* G i) (i j : ι) (hij : i ≠ j) (x : G i) (y : G j)
  (hx : x ∉ (φ i).range) (hy : y ∉ (φ j).range)

/-- The four-letter normal form of the commutator of letters from different factors. -/
def amalgamCommutatorWord : Monoid.CoprodI.Word G where
  toList := [⟨i,x⟩,⟨j,y⟩,⟨i,x⁻¹⟩,⟨j,y⁻¹⟩]
  ne_one := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · intro he; apply hx; change x = 1 at he; rw [he]; exact (φ i).range.one_mem
    · intro he; apply hy; change y = 1 at he; rw [he]; exact (φ j).range.one_mem
    · intro he
      exact hx (inv_eq_one.mp he ▸ (φ i).range.one_mem)
    · intro he
      exact hy (inv_eq_one.mp he ▸ (φ j).range.one_mem)
  chain_ne := by simp [hij, hij.symm]

/-- The distinguished amalgam commutator word is reduced. -/
theorem amalgamCommutatorWord_reduced :
    Monoid.PushoutI.Reduced φ (amalgamCommutatorWord φ i j hij x y hx hy) := by
  intro l hl
  simp only [amalgamCommutatorWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact fun h => hx ((φ i).range.inv_mem_iff.mp h)
  · exact fun h => hy ((φ j).range.inv_mem_iff.mp h)

include hij hx hy in

/-- The distinguished commutator is nontrivial in the amalgamated product. -/
theorem amalgam_commutator_ne_one (hφ : ∀ k, Function.Injective (φ k)) :
    Monoid.PushoutI.of (φ := φ) i x * Monoid.PushoutI.of (φ := φ) j y *
      (Monoid.PushoutI.of (φ := φ) i x)⁻¹ * (Monoid.PushoutI.of (φ := φ) j y)⁻¹ ≠ 1 := by
  intro he
  have he' : Monoid.PushoutI.ofCoprodI (φ := φ)
      (amalgamCommutatorWord φ i j hij x y hx hy).prod = 1 := by
    simpa [amalgamCommutatorWord, Monoid.CoprodI.Word.prod, mul_assoc] using he
  have hw := Monoid.PushoutI.Reduced.eq_empty_of_mem_range hφ
    (amalgamCommutatorWord_reduced φ i j hij x y hx hy) ⟨1, by simpa using he'.symm⟩
  have hl := congrArg Monoid.CoprodI.Word.toList hw
  simp [amalgamCommutatorWord] at hl

end Amalgam

end PolyCounterexample.GroupModel
