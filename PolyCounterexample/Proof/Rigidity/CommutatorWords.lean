module

public import PolyCounterexample.Proof.Rigidity.FullRelations
public import PolyCounterexample.Spec.FiniteSpectral
public import PolyCounterexample.Proof.Normalization.MedianConcentration
public import ThomGame.Analysis.MatrixCommutatorProducts
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Word ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n]

/-- The Hilbert--Schmidt norm of the additive matrix commutator. -/
def commError (X : CMatrix n) (U : UnitaryMatrix n) : ℝ := hsNorm (U.val * X - X * U.val)

/-- Commutator error is nonnegative. -/
theorem commError_nonneg (X : CMatrix n) (U : UnitaryMatrix n) : 0 ≤ commError X U := hsNorm_nonneg _

/-- Every matrix commutes exactly with the identity. -/
@[simp] theorem commError_one (X : CMatrix n) : commError X 1 = 0 := by simp [commError]

/-- Inverting a unitary leaves commutator error unchanged. -/
@[simp] theorem commError_inv (X : CMatrix n) (U : UnitaryMatrix n) : commError X U⁻¹ = commError X U :=
  hsNorm_unitary_star_commutator U X

/-- Commutator error is subadditive under products of unitaries. -/
theorem commError_mul (X : CMatrix n) (U V : UnitaryMatrix n) :
    commError X (U * V) ≤ commError X U + commError X V := by
  have hid : (U * V).val * X - X * (U * V).val =
      U.val * (V.val * X - X * V.val) + (U.val * X - X * U.val) * V.val := by
    change (U.val * V.val) * X - X * (U.val * V.val) = _
    noncomm_ring
  unfold commError
  rw [hid]
  exact (hsNorm_add_le _ _).trans_eq (by rw [hsNorm_unitary_mul, hsNorm_mul_unitary, add_comm])

/-- Perturbing a unitary changes commutator error by at most twice its displacement. -/
theorem commError_perturb (X : CMatrix n) (hX : matrixOpNorm X ≤ 1) (U V : UnitaryMatrix n) :
    commError X U ≤ commError X V + 2 * unitaryDist U V := by
  have hid : U.val * X - X * U.val =
      (V.val * X - X * V.val) + ((U.val - V.val) * X - X * (U.val - V.val)) := by noncomm_ring
  have he := Normalization.contraction_commutator_bound X (U.val - V.val) hX
  rw [hsNorm_sub_comm] at he
  have ht := hsNorm_add_le (V.val * X - X * V.val)
    ((U.val - V.val) * X - X * (U.val - V.val))
  rw [← hid] at ht
  change hsNorm (U.val * X - X * U.val) ≤
    hsNorm (V.val * X - X * V.val) + 2 * hsNorm (U.val - V.val)
  linarith

/-- A letterwise commutator bound extends to a word with its length as factor. -/
theorem commError_word {α : Type*} (U : α → UnitaryMatrix n) (X : CMatrix n)
    (w : ThomGame.Word α) {r : ℝ} (h : ∀ p ∈ w, commError X (U p.1) ≤ r) :
    commError X (eval U w) ≤ w.length * r := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp := h p (by simp)
    have hw := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have hs : commError X (eval U [p]) ≤ r := by
      rcases p with ⟨a, b⟩
      cases b <;> simpa [eval, FreeGroup.lift_mk] using hp
    have he := commError_mul X (eval U [p]) (eval U w)
    rw [← eval_append] at he
    change commError X (eval U (p :: w)) ≤ _ at he
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Conjugation transports matrix commutator error to the conjugated unitary relation. -/
theorem commError_conjugation (X : CMatrix n) (V g : UnitaryMatrix n) :
    commError (matrixUnitaryConjugation V⁻¹ X) g = commError X (V * g * V⁻¹) := by
  unfold commError
  rw [hsNorm_sub_comm, Normalization.conjugated_commutator_norm, inv_inv, hsNorm_sub_comm]
  rfl

/-- Right invariance rewrites distance to a conjugated relation. -/
theorem conjugation_relation_distance (V g q : UnitaryMatrix n) :
    unitaryDist (V * g * V⁻¹) q = unitaryDist (V * g) (q * V) := by
  have he := unitaryDist_mul_right (V * g) (q * V) V⁻¹
  simpa only [mul_inv_cancel_right] using he

/-- Basic commutator bounds control the finite-family Markov energy. -/
theorem finite_energy_bound (U : FullRelations.Generator → UnitaryMatrix n) (X : CMatrix n)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ g : Fin 5, commError X (U (FullRelations.basic g)) ≤ r) :
    Real.sqrt (matrixMarkovEnergy (finiteSpectralTuple (FullRelations.finiteTuple U)) X) ≤ 6 * r := by
  letI : NeZero FiniteRelations.averagingWords.length := ⟨by rw [FiniteRelations.averagingWords_length]; decide⟩
  apply Normalization.energy_sqrt_of_comm_bound _ X (by positivity)
  intro i
  have hb : ∀ a ∈ FiniteRelations.basicEntries,
      commError X (FullRelations.finiteTuple U a) ≤ r := by
    intro a ha
    have hex : ∃ g : Fin 5, a = ![FiniteRelations.x, FiniteRelations.y,
        FiniteRelations.z 0, FiniteRelations.z 1, FiniteRelations.z 2] g := by
      rcases (show a = FiniteRelations.x ∨ a = FiniteRelations.y ∨ a = FiniteRelations.z 0 ∨
          a = FiniteRelations.z 1 ∨ a = FiniteRelations.z 2 by simpa [FiniteRelations.basicEntries] using ha) with
        h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨g, rfl⟩ := hex
    simpa only [FullRelations.basic_eq_finite, FullRelations.finiteTuple, Function.comp_apply] using h g
  have hw := commError_word (FullRelations.finiteTuple U) X (FiniteRelations.averagingWords.get i)
    (fun p hp => hb p.1 (FullRelations.averaging_letters_basic _ (List.get_mem ..) p hp))
  have hl : ((FiniteRelations.averagingWords.get i).length : ℝ) ≤ 12 := by
    exact_mod_cast FiniteRelations.averagingWords_word_length _ (List.get_mem ..)
  change commError X (eval (FullRelations.finiteTuple U) (FiniteRelations.averagingWords.get i)) ≤ _
  nlinarith

end PolyCounterexample.Rigidity
