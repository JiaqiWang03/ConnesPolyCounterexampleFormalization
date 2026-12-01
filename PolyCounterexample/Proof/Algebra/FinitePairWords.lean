module

public import PolyCounterexample.Spec.FinitePairWords
public import PolyCounterexample.Proof.Algebra.FinitePairGroup
public import PolyCounterexample.Proof.Algebra.AdditiveWordBlocks
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.FinitePair

open GroupData ThomGame.Word
open scoped BigOperators

/-- A bounded block has the stated length bound. -/
theorem bounded_block_length {α β : Type*} (l : List α) (letter : α → β) (v : α → ZMod 5) :
    (l.flatMap (fun i => List.replicate (v i).val (letter i, true))).length ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : (v i).val < 5 := ZMod.val_lt _
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons]
    omega

/-- Computes the length of a coefficient block. -/
theorem coefficientBlock_length {r : ℕ} (letter : Fin r → Alphabet r) (v : Fin r → ZMod 5) :
    (coefficientBlock letter v).length ≤ 4 * r := by
  simpa only [coefficientBlock, List.length_finRange] using
    bounded_block_length (List.finRange r) letter v

/-- Computes the length of a normal word. -/
theorem normalWord_length {r : ℕ} (g : GroupData r) : (normalWord g).length ≤ 4 + 8 * r := by
  have ha : g.scalar.val < 5 := ZMod.val_lt _
  have hb := coefficientBlock_length vectorLetter g.vector
  have hc := coefficientBlock_length centralLetter (fun i => g.central i - g.scalar * g.vector i)
  simp only [normalWord, List.length_append, List.length_replicate]
  omega

/-- Every normal word has length at most 28. -/
theorem normalWord_length_le_28 {r : ℕ} (hr : r ≤ 3) (g : GroupData r) :
    (normalWord g).length ≤ 28 := (normalWord_length g).trans (by omega)

/-- Addition of scalar exponents corresponds to multiplication of scalar roots. -/
theorem scalarRoot_add {r : ℕ} (a b : ZMod 5) :
    (scalarRoot (a + b) : GroupData r) = scalarRoot a * scalarRoot b := by
  ext i <;> simp [scalarRoot]

/-- Addition of vectors corresponds to multiplication of vector roots. -/
theorem vectorRoot_add {r : ℕ} (a b : Fin r → ZMod 5) :
    vectorRoot (a + b) = vectorRoot a * vectorRoot b := by
  ext i <;> simp [vectorRoot]

/-- Addition of central exponents corresponds to multiplication of central roots. -/
theorem centralRoot_add {r : ℕ} (a b : Fin r → ZMod 5) :
    centralRoot (a + b) = centralRoot a * centralRoot b := by
  ext i <;> simp [centralRoot]

/-- The coordinate exponents of a product are the sums of the component exponents. -/
theorem coordinate_exponent_sum {r : ℕ} (v : Fin r → ZMod 5) :
    (∑ i, (v i).val • (Pi.single i 1 : Fin r → ZMod 5)) = v := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp [Pi.single_apply, smul_ite, nsmul_eq_mul]

/-- Evaluation of a scalar block gives the corresponding scalar root. -/
theorem eval_scalar_block {r : ℕ} (a : ZMod 5) :
    eval (generator (r := r)) (List.replicate a.val (scalarLetter, true)) = scalarRoot a := by
  rw [eval_positive_replicate]
  change scalarRoot (1 : ZMod 5) ^ a.val = (scalarRoot a : GroupData r)
  rw [additive_root_pow scalarRoot rfl scalarRoot_add]
  simp [nsmul_eq_mul]

/-- Evaluation of a vector block gives the corresponding vector root. -/
theorem eval_vector_block {r : ℕ} (v : Fin r → ZMod 5) :
    eval generator (coefficientBlock vectorLetter v) = vectorRoot v := by
  unfold coefficientBlock
  rw [eval_additive_blocks generator vectorRoot rfl vectorRoot_add vectorLetter
    (fun i => Pi.single i 1) (fun i => (v i).val) (fun _ => rfl), coordinate_exponent_sum]

/-- Evaluation of the central block has the expected normal form. -/
theorem eval_central_block {r : ℕ} (v : Fin r → ZMod 5) :
    eval generator (coefficientBlock centralLetter v) = centralRoot v := by
  unfold coefficientBlock
  rw [eval_additive_blocks generator centralRoot rfl centralRoot_add centralLetter
    (fun i => Pi.single i 1) (fun i => (v i).val) (fun _ => rfl), coordinate_exponent_sum]

/-- Evaluating the normal word recovers its group element. -/
theorem normalWord_eval {r : ℕ} (g : GroupData r) : eval generator (normalWord g) = g := by
  simp only [normalWord, eval_append, eval_scalar_block, eval_vector_block, eval_central_block]
  exact (normal_form g).symm

end PolyCounterexample.FinitePair
