module

public import PolyCounterexample.Spec.FullRelations
public import PolyCounterexample.Proof.Spectral.FiniteFifthPowers
import Mathlib.Tactic

@[expose] public section
set_option maxRecDepth 10000

namespace PolyCounterexample.FullRelations

open ThomGame.Word ThomGame.Analysis

/-- The original full system has 97 relations. -/
theorem equations_length : equations.length = 97 := by decide

/-- Evaluation commutes with relabeling letters of a signed word. -/
theorem eval_map {α β G : Type*} [Group G] (f : α → β) (U : β → G) (w : ThomGame.Word α) :
    eval U (w.map (fun p => (f p.1, p.2))) = eval (U ∘ f) w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | false => simpa [eval, FreeGroup.lift_mk, Function.comp_def] using
        congrArg (fun q => (U (f a))⁻¹ * q) ih
    | true => simpa [eval, FreeGroup.lift_mk, Function.comp_def] using
        congrArg (fun q => U (f a) * q) ih

variable {n : ℕ} {U : Generator → UnitaryMatrix n} {ε : ℝ}

/-- The augmented full system has 98 relations. -/
theorem equations98_length : equations98.length = 98 := by
  simp [equations98, equations_length]

/-- The augmented defects are the original defects plus the involution test. -/
theorem defects98_iff : Defects98 U ε ↔ Defects U ε ∧ unitaryDist (U v ^ 2) 1 ≤ ε := by
  have hi : unitaryDist (eval U involutionEquation.left) (eval U involutionEquation.right) =
      unitaryDist (U v ^ 2) 1 := by
    simp only [involutionEquation, eval_append, eval_generator, eval_nil, pow_two]
  constructor
  · intro h
    exact ⟨fun r hr ↦ h r (List.mem_append_left _ hr),
      hi ▸ h involutionEquation (by simp [equations98])⟩
  · rintro ⟨h, hv⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact hi.symm ▸ hv

/-- Strict defects imply ordinary defects. -/
theorem StrictDefects.le (h : StrictDefects U ε) : Defects U ε := fun r hr => (h r hr).le

/-- Full defects restrict to the finite-family defects. -/
theorem Defects.finite (h : Defects U ε) : FiniteRelations.Defects (finiteTuple U) ε := by
  intro r hr
  have he := h (finiteEquation r) (by
    unfold equations
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)))
  simpa only [finiteEquation, eval_map, finiteTuple] using he

/-- Full defects imply each of the fifteen integer-relation defects. -/
theorem Defects.integer (h : Defects U ε) (i : Fin 15) :
    unitaryLength (eval (actionTuple U) (IntegerRelations.relator i)) ≤ ε := by
  have hr : IntegerRelations.relator i ∈ IntegerRelations.relators := List.get_mem ..
  have he := h (integerEquation (IntegerRelations.relator i)) (by
    unfold equations
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨_, hr, rfl⟩)))
  simpa only [integerEquation, eval_map, eval_nil, actionTuple, unitaryLength] using he

/-- Full defects imply every action compression relation. -/
theorem Defects.compression (h : Defects U ε) (i : Fin 6) (g : Fin 5) :
    unitaryDist (U (actionGenerator i) * U (basic g))
      ((if basic g = z (actionPair i).2 then eval U (targetWord i) else U (basic g)) *
        U (actionGenerator i)) ≤ ε := by
  have hm : compressionEquation i g ∈ equations := by
    unfold equations
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨i, List.mem_finRange i, g, List.mem_finRange g, rfl⟩)
  have he := h _ hm
  simpa only [compressionEquation, eval_append, eval_generator, apply_ite] using he

/-- Full defects imply centralization by the distinguished element `v`. -/
theorem Defects.centralization (h : Defects U ε) (g : Fin 5) :
    unitaryDist (U v * U (basic g)) (U (basic g) * U v) ≤ ε := by
  have hm : centralizationEquation g ∈ equations := by
    unfold equations
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨g, List.mem_finRange g, rfl⟩
  simpa only [centralizationEquation, eval_append, eval_generator] using h _ hm

/-- Each basic finite generator occurs as a one-letter averaging word. -/
theorem basic_mem_averaging (g : Fin 5) :
    generator (![FiniteRelations.x, FiniteRelations.y, FiniteRelations.z 0,
      FiniteRelations.z 1, FiniteRelations.z 2] g) ∈ FiniteRelations.averagingWords := by
  fin_cases g <;> decide

/-- Every letter in an averaging word is a basic finite generator. -/
theorem averaging_letters_basic : ∀ w ∈ FiniteRelations.averagingWords,
    ∀ p ∈ w, p.1 ∈ FiniteRelations.basicEntries := by decide

/-- The five basic full generators agree with their finite-system counterparts. -/
theorem basic_eq_finite (g : Fin 5) : basic g =
    finiteGenerator (![FiniteRelations.x, FiniteRelations.y, FiniteRelations.z 0,
      FiniteRelations.z 1, FiniteRelations.z 2] g) := by fin_cases g <;> rfl

end PolyCounterexample.FullRelations
