module

public import PolyCounterexample.Spec.FiniteRelations
public import PolyCounterexample.Proof.Spectral.ApproximateConjugation
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxRecDepth 10000

namespace PolyCounterexample.FiniteRelations

open ThomGame.Word ThomGame.Analysis Certificate

theorem equations_length : equations.length = 47 := by decide

theorem averagingWords_length : averagingWords.length = 375 := by decide

theorem averagingWords_word_length : ∀ w ∈ averagingWords, w.length ≤ 12 := by decide

theorem crossing_mem (i : Fin 7) :
    crossingEquation (crossingA i) (crossingB i) (crossingQ i) ∈ equations := by
  have h : ∀ i : Fin 7,
      crossingEquation (crossingA i) (crossingB i) (crossingQ i) ∈ equations := by decide
  exact h i

theorem central_mem (i : Fin 7) : commuteEquation (crossingQ i) (crossingA i) ∈ equations := by
  have h : ∀ i : Fin 7, commuteEquation (crossingQ i) (crossingA i) ∈ equations := by decide
  exact h i

theorem power_mem (i : Fin 7) : powerEquation (crossingA i) ∈ equations := by
  have h : ∀ i : Fin 7, powerEquation (crossingA i) ∈ equations := by decide
  exact h i

theorem eval_replicate {G : Type*} [Group G] (U : Generator → G) (a : Generator) (n : ℕ) :
    eval U (List.replicate n (a, true)) = U a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    change eval U ([(a, true)] ++ List.replicate n (a, true)) = _
    rw [eval_append, ih]
    simp [eval, FreeGroup.lift_mk, pow_succ']

/-- Lemma 3.1, for every one of the seven commutator entries. -/
theorem finite_commutator_fifth_powers {n : ℕ}
    (U : Generator → UnitaryMatrix n) (ε : ℝ) (h : Defects U ε) (i : Fin 7) :
    unitaryLength (U (crossingQ i) ^ 5) ≤ 17 * ε := by
  let L := matrixInvariantLength n
  let a := U (crossingA i)
  let b := U (crossingB i)
  let q := U (crossingQ i)
  have hc := h _ (crossing_mem i)
  have hz := h _ (central_mem i)
  have hp := h _ (power_mem i)
  simp only [crossingEquation, commuteEquation] at hc hz
  simp only [eval, FreeGroup.lift_mk, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Bool.cond_true, mul_one] at hc hz
  simp only [powerEquation, eval_replicate, eval_nil] at hp
  rw [unitaryDist_eq_length] at hc hz hp
  have hcross : L.dist (a * b * a⁻¹) (q * b) ≤ ε := by
    change L.value (a * b * a⁻¹ * (q * b)⁻¹) ≤ ε
    convert hc using 1 <;> dsimp [L, a, b, q, matrixInvariantLength] <;> congr 1 <;> group
  have hcenter : L.dist (a * q * a⁻¹) q ≤ ε := by
    have he : L.dist (a * q * a⁻¹) q = L.dist (q * a) (a * q) := by
      calc
        _ = L.dist ((a * q * a⁻¹) * a) (q * a) := (L.dist_mul_right _ _ a).symm
        _ = L.dist (a * q) (q * a) := by congr 1; group
        _ = _ := L.dist_comm _ _
    rw [he]
    exact hz
  apply L.commutator_fifth_power a b q ε hcross hcenter
  change unitaryLength (U (crossingA i) ^ 5) ≤ ε
  simpa only [inv_one, mul_one] using hp

end PolyCounterexample.FiniteRelations
