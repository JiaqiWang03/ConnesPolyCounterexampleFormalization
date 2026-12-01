module

public import PolyCounterexample.Proof.Spectral.FinitePairInputs
public import PolyCounterexample.Proof.Spectral.ApproximateBlockCrossing
public import PolyCounterexample.Proof.Algebra.FinitePairWords
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair

open Certificate Certificate.InvariantLength ThomGame.Word

/-- The central coordinate remaining after removing the scalar--vector contribution. -/
def centralExponent {r : ℕ} (g : GroupData r) (i : Fin r) : ZMod 5 :=
  g.central i - g.scalar * g.vector i

theorem centralExponent_mul {r : ℕ} (g h : GroupData r) :
    centralExponent (g * h) =
      fun i => -(h.scalar * g.vector i) + centralExponent g i + centralExponent h i := by
  funext i
  simp only [centralExponent, GroupData.mul_central, GroupData.mul_scalar,
    GroupData.mul_vector, Pi.add_apply]
  ring

namespace Input

variable {r : ℕ} {G : Type*} [Group G]

/-- Evaluation of the fixed normal word, with no exact relation assumed. -/
def normalValue (V : Input r G) (g : GroupData r) : G :=
  residuePower V.scalar g.scalar * residueBlock (List.finRange r) V.vector g.vector *
    residueBlock (List.finRange r) V.central (centralExponent g)

theorem eval_coefficientBlock (V : Input r G) (letter : Fin r → Alphabet r)
    (v : Fin r → ZMod 5) :
    eval V.generator (coefficientBlock letter v) =
      residueBlock (List.finRange r) (fun i => V.generator (letter i)) v := by
  unfold coefficientBlock
  generalize List.finRange r = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, eval_append, eval_positive_replicate,
      residueBlock_cons, residuePower, ih]

theorem normalValue_eq_eval (V : Input r G) (g : GroupData r) :
    V.normalValue g = eval V.generator (normalWord g) := by
  simp only [normalWord, eval_append, eval_positive_replicate, eval_coefficientBlock]
  rfl

@[simp] theorem normalValue_one (V : Input r G) : V.normalValue 1 = 1 := by
  simp [normalValue, centralExponent, residuePower, residueBlock]

theorem normalValue_multiplication (V : Input r G) (L : InvariantLength G) (δ : ℝ)
    (hδ : 0 ≤ δ) (hV : V.Defects L δ) (g h : GroupData r) :
    L.dist (V.normalValue g * V.normalValue h) (V.normalValue (g * h)) ≤
      (96 * (r : ℝ)^2 + 319 * r + 1) * δ := by
  let l := List.finRange r
  let A := residuePower V.scalar g.scalar
  let B := residueBlock l V.vector g.vector
  let C := residueBlock l V.central (centralExponent g)
  let D := residuePower V.scalar h.scalar
  let E := residueBlock l V.vector h.vector
  let F := residueBlock l V.central (centralExponent h)
  let K := residueBlock l V.central (fun i => -(h.scalar * g.vector i))
  have hCD : L.dist (C * D) (D * C) ≤ 16 * r * δ := by
    have he := L.residuePower_block_commute V.scalar h.scalar l V.central
      (centralExponent g) δ hδ (fun i _ => by
        rw [L.dist_comm]; exact hV.central_scalar i)
    rw [L.dist_comm] at he
    simpa only [l, List.length_finRange] using he
  have hCE : L.dist (C * E) (E * C) ≤ 16 * (r : ℝ)^2 * δ := by
    have he := L.residueBlocks_commute l l V.central V.vector
      (centralExponent g) h.vector δ hδ (fun i _ j _ => hV.central_vector i j)
    simpa only [l, List.length_finRange, pow_two, mul_assoc] using he
  have hBD : L.dist (B * D) (D * B * K) ≤ (300 * r + 16 * (r : ℝ)^2) * δ := by
    have he := L.residueBlock_crossing l V.scalar V.vector V.central g.vector h.scalar δ hδ
      (fun i _ => hV.crossing i) (fun i _ => hV.central_scalar i)
      (fun i _ j _ => hV.central_vector i j) (fun i _ => hV.central_fifth i)
    simpa only [l, List.length_finRange] using he
  have hKE : L.dist (K * E) (E * K) ≤ 16 * (r : ℝ)^2 * δ := by
    have he := L.residueBlocks_commute l l V.central V.vector
      (fun i => -(h.scalar * g.vector i)) h.vector δ hδ (fun i _ j _ => hV.central_vector i j)
    simpa only [l, List.length_finRange, pow_two, mul_assoc] using he
  have h₁ : L.dist ((A * B * C) * (D * E * F)) (A * B * D * C * E * F) ≤ 16 * r * δ := by
    have he := hCD
    rw [← L.dist_mul_left (A * B) _ _, ← L.dist_mul_right _ _ (E * F)] at he
    simpa only [mul_assoc] using he
  have h₂ : L.dist (A * B * D * C * E * F) (A * B * D * E * C * F) ≤ 16 * (r : ℝ)^2 * δ := by
    have he := hCE
    rw [← L.dist_mul_left (A * B * D) _ _, ← L.dist_mul_right _ _ F] at he
    simpa only [mul_assoc] using he
  have h₃ : L.dist (A * B * D * E * C * F) (A * D * B * K * E * C * F) ≤
      (300 * r + 16 * (r : ℝ)^2) * δ := by
    have he := hBD
    rw [← L.dist_mul_left A _ _, ← L.dist_mul_right _ _ (E * C * F)] at he
    simpa only [mul_assoc] using he
  have h₄ : L.dist (A * D * B * K * E * C * F) (A * D * B * E * K * C * F) ≤
      16 * (r : ℝ)^2 * δ := by
    have he := hKE
    rw [← L.dist_mul_left (A * D * B) _ _, ← L.dist_mul_right _ _ (C * F)] at he
    simpa only [mul_assoc] using he
  have hcollect := (L.dist_triangle _ _ _).trans (add_le_add h₁
    ((L.dist_triangle _ _ _).trans (add_le_add h₂
      ((L.dist_triangle _ _ _).trans (add_le_add h₃ h₄)))))
  have hA : L.dist (A * D) (residuePower V.scalar (g * h).scalar) ≤ δ :=
    L.residuePower_add _ _ _ δ hδ hV.scalar_fifth
  have hB : L.dist (B * E) (residueBlock l V.vector (g * h).vector) ≤
      (16 * (r : ℝ)^2 + r) * δ := by
    have he := L.residueBlock_add l V.vector g.vector h.vector δ hδ
      (fun i _ => hV.vector_fifth i) (fun i _ j _ => hV.vectors_commute i j)
    simpa only [B, E, l, List.length_finRange, GroupData.mul_vector, Pi.add_def] using he
  have hKC : L.dist (K * C)
      (residueBlock l V.central (fun i => -(h.scalar * g.vector i) + centralExponent g i)) ≤
        (16 * (r : ℝ)^2 + r) * δ := by
    have he := L.residueBlock_add l V.central (fun i => -(h.scalar * g.vector i)) (centralExponent g) δ hδ
      (fun i _ => hV.central_fifth i) (fun i _ j _ => hV.centrals_commute i j)
    simpa only [l, List.length_finRange] using he
  have hCF : L.dist
      (residueBlock l V.central (fun i => -(h.scalar * g.vector i) + centralExponent g i) * F)
      (residueBlock l V.central (centralExponent (g * h))) ≤ (16 * (r : ℝ)^2 + r) * δ := by
    rw [centralExponent_mul]
    have he := L.residueBlock_add l V.central (fun i => -(h.scalar * g.vector i) + centralExponent g i) (centralExponent h) δ hδ
      (fun i _ => hV.central_fifth i) (fun i _ j _ => hV.centrals_commute i j)
    simpa only [l, List.length_finRange] using he
  have hC : L.dist (K * C * F) (residueBlock l V.central (centralExponent (g * h))) ≤
      2 * (16 * (r : ℝ)^2 + r) * δ := by
    have he := hKC
    rw [← L.dist_mul_right _ _ F] at he
    have ht := (L.dist_triangle _ _ _).trans (add_le_add he hCF)
    exact ht.trans (by ring_nf; rfl)
  have hmerge := (L.dist_mul_mul _ _ _ _).trans
    (add_le_add ((L.dist_mul_mul _ _ _ _).trans (add_le_add hA hB)) hC)
  change L.dist (((A * D) * (B * E)) * (K * C * F)) (V.normalValue (g * h)) ≤ _ at hmerge
  have he : L.dist (V.normalValue g * V.normalValue h) (V.normalValue (g * h)) ≤
      (16 * r * δ + (16 * (r : ℝ)^2 * δ +
        ((300 * r + 16 * (r : ℝ)^2) * δ + 16 * (r : ℝ)^2 * δ))) +
        ((δ + (16 * (r : ℝ)^2 + r) * δ) + 2 * (16 * (r : ℝ)^2 + r) * δ) := by
    have hm : L.dist (A * D * B * E * K * C * F) (V.normalValue (g * h)) ≤
        (δ + (16 * (r : ℝ)^2 + r) * δ) + 2 * (16 * (r : ℝ)^2 + r) * δ := by
      simpa only [mul_assoc] using hmerge
    exact (L.dist_triangle _ _ _).trans (add_le_add hcollect hm)
  convert he using 1 <;> ring

/-- The rank-independent `2048 * δ` multiplicativity bound for normal words. -/
theorem normalValue_multiplication_le (V : Input r G) (L : InvariantLength G) (δ : ℝ)
    (hδ : 0 ≤ δ) (hV : V.Defects L δ) (hr : r ≤ 3) (g h : GroupData r) :
    L.dist (V.normalValue g * V.normalValue h) (V.normalValue (g * h)) ≤ 2048 * δ := by
  refine (V.normalValue_multiplication L δ hδ hV g h).trans ?_
  have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr2 : (r : ℝ)^2 ≤ 9 := by nlinarith
  exact mul_le_mul_of_nonneg_right (by nlinarith : 96 * (r : ℝ)^2 + 319 * r + 1 ≤ 2048) hδ

end Input

end PolyCounterexample.FinitePair
