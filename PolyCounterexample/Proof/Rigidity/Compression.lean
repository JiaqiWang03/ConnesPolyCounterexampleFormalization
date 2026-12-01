module

public import PolyCounterexample.Proof.Rigidity.CommutatorWords
public import PolyCounterexample.Proof.Rigidity.ReflectionBudgets
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Word ThomGame.Analysis FullRelations
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n]

/-- A right-invariance identity for unitary crossing relations. -/
theorem crossing_distance (a b q : UnitaryMatrix n) :
    unitaryDist q (a * b * a⁻¹ * b⁻¹) = unitaryDist (a * b) (q * b * a) := by
  have hq : q * b * a * (a⁻¹ * b⁻¹) = q := by group
  simpa only [hq, ← mul_assoc, unitaryDist_comm] using
    unitaryDist_mul_right (a * b) (q * b * a) (a⁻¹ * b⁻¹)

/-- Crossing relations and basic commutator errors bound the crossed generator error. -/
theorem crossing_commutator_bound (X : CMatrix n) (hX : matrixOpNorm X ≤ 1)
    (a b q : UnitaryMatrix n) {r ε : ℝ}
    (ha : commError X a ≤ r) (hb : commError X b ≤ r)
    (hc : unitaryDist (a * b) (q * b * a) ≤ ε) :
    commError X q ≤ 4 * r + 2 * ε := by
  have h1 := commError_mul X a b
  have h2 := commError_mul X (a*b) a⁻¹
  have h3 := commError_mul X (a*b*a⁻¹) b⁻¹
  rw [commError_inv] at h2 h3
  have hp := commError_perturb X hX q (a*b*a⁻¹*b⁻¹)
  rw [crossing_distance] at hp
  linarith

/-- The four-letter compression target has commutator error at most `16 * r + 8 * ε`. -/
theorem compression_target_bound (U : Generator → UnitaryMatrix n) {ε r : ℝ}
    (h : Defects U ε) (X : CMatrix n) (hX : matrixOpNorm X ≤ 1)
    (hc : ∀ g : Fin 5, commError X (U (basic g)) ≤ r) (j : Fin 6) :
    commError X (eval U (targetWord j)) ≤ 16 * r + 8 * ε := by
  have hx : commError X (U x) ≤ r := hc 0
  have hy : commError X (U y) ≤ r := hc 1
  have hz (i : Fin 3) : commError X (U (z i)) ≤ r := by
    have he := hc ⟨2+i.val, by omega⟩
    fin_cases i <;> exact he
  have hd (i : Fin 3) : commError X (U (FullRelations.d i)) ≤ 4*r+2*ε := by
    have hm : FiniteRelations.crossingEquation FiniteRelations.x (FiniteRelations.z i)
        (FiniteRelations.d i) ∈ FiniteRelations.equations := by fin_cases i <;> decide
    have he := h.finite _ hm
    have he' : unitaryDist (U x * U (z i)) (U (FullRelations.d i) * U (z i) * U x) ≤ ε := by
      simpa [FiniteRelations.crossingEquation, eval, FreeGroup.lift_mk, finiteTuple,
        FullRelations.x, FullRelations.z, FullRelations.d, mul_assoc] using he
    exact crossing_commutator_bound X hX _ _ _ hx (hz i) he'
  have he (i : Fin 3) : commError X (U (FullRelations.e i)) ≤ 4*r+2*ε := by
    have hm : FiniteRelations.crossingEquation FiniteRelations.y (FiniteRelations.z i)
        (FiniteRelations.e i) ∈ FiniteRelations.equations := by fin_cases i <;> decide
    have hh := h.finite _ hm
    have hh' : unitaryDist (U y * U (z i)) (U (FullRelations.e i) * U (z i) * U y) ≤ ε := by
      simpa [FiniteRelations.crossingEquation, eval, FreeGroup.lift_mk, finiteTuple,
        FullRelations.y, FullRelations.z, FullRelations.e, mul_assoc] using hh
    exact crossing_commutator_bound X hX _ _ _ hy (hz i) hh'
  have hw := commError_word U X (targetWord j) (r := 4*r+2*ε) (by
    intro p hp
    simp only [targetWord, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hd _
    · exact he _
    · exact hd _
    · exact he _)
  have hlen : (targetWord j).length = 4 := rfl
  rw [hlen] at hw
  norm_num only [Nat.cast_ofNat] at hw
  linarith

/-- Conjugating by an action preserves a uniform basic commutator bound. -/
theorem compressed_basic_commutator (U : Generator → UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ RigidityParameters.relationTolerance) (h : Defects U ε)
    (X : CMatrix n) (hX : matrixOpNorm X ≤ 1)
    (hc : ∀ g : Fin 5, commError X (U (basic g)) ≤ NormalizationParameters.epsilon)
    (j : Fin 6) (g : Fin 5) :
    commError (matrixUnitaryConjugation (U (actionGenerator j))⁻¹ X) (U (basic g)) ≤
      28 * NormalizationParameters.epsilon := by
  have heps := hsmall.trans RigidityParameters.relationTolerance_le_epsilon
  have hpos := NormalizationParameters.epsilon_pos
  let q := if basic g = z (actionPair j).2 then eval U (targetWord j) else U (basic g)
  have hd : unitaryDist (U (actionGenerator j) * U (basic g) * (U (actionGenerator j))⁻¹) q ≤ ε := by
    rw [conjugation_relation_distance]
    exact h.compression j g
  have hq : commError X q ≤ 16 * NormalizationParameters.epsilon + 8 * ε := by
    dsimp only [q]
    split
    · exact compression_target_bound U h X hX hc j
    · have hg := hc g; linarith
  rw [commError_conjugation]
  have hp := commError_perturb X hX (U (actionGenerator j) * U (basic g) * (U (actionGenerator j))⁻¹) q
  linarith

end PolyCounterexample.Rigidity
