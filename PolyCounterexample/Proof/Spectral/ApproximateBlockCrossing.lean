module

public import PolyCounterexample.Proof.Spectral.ApproximateBlocks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G ι : Type*} [Group G] (L : InvariantLength G)

theorem negative_product_val (s t : ZMod 5) :
    (4 * (s.val * t.val)) % 5 = (-(t * s)).val := by
  rw [← ZMod.val_natCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have he : (4 : ZMod 5) = -1 := by decide
  rw [he]
  ring

/-- Move a scalar power left across a vector power, with the resulting
central correction in its canonical residue class. -/
theorem residuePower_crossing (a b q : G) (s t : ZMod 5) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcross : L.dist (a * b) (q * b * a) ≤ δ)
    (hqa : L.dist (q * a) (a * q) ≤ δ)
    (hqb : L.dist (q * b) (b * q) ≤ δ)
    (hq : L.value (q ^ 5) ≤ δ) :
    L.dist (residuePower b s * residuePower a t)
      (residuePower a t * residuePower b s * residuePower q (-(t * s))) ≤ 300 * δ := by
  have hs : (s.val : ℝ) ≤ 4 := by exact_mod_cast (show s.val ≤ 4 by have := ZMod.val_lt s; omega)
  have ht : (t.val : ℝ) ≤ 4 := by exact_mod_cast (show t.val ≤ 4 by have := ZMod.val_lt t; omega)
  have hn : (0 : ℝ) ≤ s.val * t.val := by positivity
  have hst : (s.val : ℝ) * t.val ≤ 16 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s.val, Nat.cast_nonneg (α := ℝ) t.val]
  have hb : 2 * (s.val : ℝ) * t.val * (s.val + t.val) ≤ 256 := by
    calc
      _ = 2 * ((s.val : ℝ) * t.val) * (s.val + t.val) := by ring
      _ ≤ 2 * 16 * 8 := by gcongr; linarith
      _ = _ := by norm_num
  have hc := (L.reverse_crossing_powers a b q δ hδ hcross hqa hqb hq s.val t.val).trans
    (mul_le_mul_of_nonneg_right hb hδ)
  have hdiv : 4 * (s.val * t.val) / 5 ≤ 12 := by
    have hst' : s.val * t.val ≤ 16 := by exact_mod_cast hst
    omega
  have hr := (L.power_mod_five q (4 * (s.val * t.val))).trans
    ((mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (show (4 * (s.val * t.val) / 5 : ℕ) ≤ (12 : ℝ) by
        exact_mod_cast hdiv) hδ))
  rw [negative_product_val] at hr
  have hqa' := L.residuePower_commute q a (-(t * s)) t δ hδ hqa
  have hqb' := L.residuePower_commute q b (-(t * s)) s δ hδ hqb
  have hreduce : L.dist (q ^ (4 * (s.val * t.val)) * a ^ t.val * b ^ s.val)
      (residuePower q (-(t * s)) * residuePower a t * residuePower b s) ≤ 12 * δ := by
    simpa only [L.dist_mul_right, residuePower] using hr
  have hmove₁ : L.dist
      (residuePower q (-(t * s)) * residuePower a t * residuePower b s)
      (residuePower a t * residuePower q (-(t * s)) * residuePower b s) ≤ 16 * δ := by
    rwa [L.dist_mul_right]
  have hmove₂ : L.dist
      (residuePower a t * residuePower q (-(t * s)) * residuePower b s)
      (residuePower a t * residuePower b s * residuePower q (-(t * s))) ≤ 16 * δ := by
    simpa only [mul_assoc, L.dist_mul_left] using hqb'
  have he := (L.dist_triangle _ _ _).trans (add_le_add hreduce
    ((L.dist_triangle _ _ _).trans (add_le_add hmove₁ hmove₂)))
  have he' := (L.dist_triangle _ _ _).trans (add_le_add hc he)
  exact he'.trans (by ring_nf; rfl)

/-- Move a residue power across an entire residue block, accumulating the
crossing and commutation errors into the stated quadratic length bound. -/
theorem residueBlock_crossing (l : List ι) (a : G) (b q : ι → G)
    (v : ι → ZMod 5) (t : ZMod 5) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcross : ∀ i ∈ l, L.dist (a * b i) (q i * b i * a) ≤ δ)
    (hqa : ∀ i ∈ l, L.dist (q i * a) (a * q i) ≤ δ)
    (hqb : ∀ i ∈ l, ∀ j ∈ l, L.dist (q i * b j) (b j * q i) ≤ δ)
    (hq : ∀ i ∈ l, L.value (q i ^ 5) ≤ δ) :
    L.dist (residueBlock l b v * residuePower a t)
      (residuePower a t * residueBlock l b v * residueBlock l q (fun i => -(t * v i))) ≤
        (300 * l.length + 16 * (l.length : ℝ)^2) * δ := by
  induction l with
  | nil => simp [L.dist_self]
  | cons i l ih =>
    have ht := ih (fun j hj => hcross j (by simp [hj]))
      (fun j hj => hqa j (by simp [hj]))
      (fun j hj k hk => hqb j (by simp [hj]) k (by simp [hk]))
      (fun j hj => hq j (by simp [hj]))
    have hp := L.residuePower_crossing a (b i) (q i) (v i) t δ hδ
      (hcross i (by simp)) (hqa i (by simp)) (hqb i (by simp) i (by simp)) (hq i (by simp))
    have hm := L.residuePower_block_commute (q i) (-(t * v i)) l b v δ hδ
      (fun j hj => hqb i (by simp) j (by simp [hj]))
    let A := residuePower a t
    let B := residuePower (b i) (v i)
    let Q := residuePower (q i) (-(t * v i))
    let Bt := residueBlock l b v
    let Qt := residueBlock l q (fun j => -(t * v j))
    have h₁ : L.dist ((B * Bt) * A) ((B * A) * Bt * Qt) ≤
        (300 * l.length + 16 * (l.length : ℝ)^2) * δ := by
      simpa only [mul_assoc, L.dist_mul_left] using ht
    have h₂ : L.dist ((B * A) * Bt * Qt) ((A * B * Q) * Bt * Qt) ≤ 300 * δ := by
      simpa only [L.dist_mul_right] using hp
    have h₃ : L.dist ((A * B * Q) * Bt * Qt) ((A * B * Bt) * (Q * Qt)) ≤
        16 * l.length * δ := by
      have he := hm
      rw [← L.dist_mul_left (A * B) _ _, ← L.dist_mul_right _ _ Qt] at he
      simpa only [mul_assoc] using he
    have he := (L.dist_triangle _ _ _).trans (add_le_add h₁
      ((L.dist_triangle _ _ _).trans (add_le_add h₂ h₃)))
    simp only [residueBlock_cons]
    change L.dist ((B * Bt) * A) (A * (B * Bt) * (Q * Qt)) ≤ _
    rw [← mul_assoc A B Bt]
    refine he.trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hδ]

end PolyCounterexample.Certificate.InvariantLength
