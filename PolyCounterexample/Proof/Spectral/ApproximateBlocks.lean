module

public import PolyCounterexample.Proof.Spectral.ApproximateFiniteOrder
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G ι : Type*} [Group G] (L : InvariantLength G)

/-- The positive power of `a` represented by a residue class modulo five. -/
def residuePower (a : G) (t : ZMod 5) : G := a ^ t.val

/-- The ordered product of residue powers indexed by a list. -/
def residueBlock (l : List ι) (a : ι → G) (v : ι → ZMod 5) : G :=
  (l.map (fun i => residuePower (a i) (v i))).prod

@[simp] theorem residueBlock_nil (a : ι → G) (v : ι → ZMod 5) :
    residueBlock [] a v = 1 := rfl

@[simp] theorem residueBlock_cons (i : ι) (l : List ι) (a : ι → G) (v : ι → ZMod 5) :
    residueBlock (i :: l) a v = residuePower (a i) (v i) * residueBlock l a v := rfl

theorem residuePower_add (a : G) (s t : ZMod 5) (δ : ℝ)
    (hδ : 0 ≤ δ) (ha : L.value (a ^ 5) ≤ δ) :
    L.dist (residuePower a s * residuePower a t) (residuePower a (s + t)) ≤ δ := by
  have hs := ZMod.val_lt s
  have ht := ZMod.val_lt t
  have hq : (s.val + t.val) / 5 ≤ 1 := by omega
  have he := L.power_mod_five a (s.val + t.val)
  unfold residuePower
  rw [← pow_add, ZMod.val_add]
  exact he.trans ((mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (by
    have hq' : ((s.val + t.val) / 5 : ℕ) ≤ (1 : ℝ) := by exact_mod_cast hq
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq' hδ))

theorem residuePower_commute (a b : G) (s t : ZMod 5) (δ : ℝ)
    (hδ : 0 ≤ δ) (hab : L.dist (a * b) (b * a) ≤ δ) :
    L.dist (residuePower a s * residuePower b t)
      (residuePower b t * residuePower a s) ≤ 16 * δ := by
  have hs : (s.val : ℝ) ≤ 4 := by exact_mod_cast (show s.val ≤ 4 by have := ZMod.val_lt s; omega)
  have ht : (t.val : ℝ) ≤ 4 := by exact_mod_cast (show t.val ≤ 4 by have := ZMod.val_lt t; omega)
  have he := L.commute_powers a b s.val t.val
  exact he.trans ((mul_le_mul_of_nonneg_left hab (by positivity)).trans (by
    have hst : (s.val : ℝ) * t.val ≤ 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) s.val, Nat.cast_nonneg (α := ℝ) t.val]
    exact mul_le_mul_of_nonneg_right hst hδ))

theorem commute_list_product (a : G) (l : List ι) (b : ι → G) (η : ℝ)
    (hab : ∀ i ∈ l, L.dist (a * b i) (b i * a) ≤ η) :
    L.dist (a * (l.map b).prod) ((l.map b).prod * a) ≤ (l.length : ℝ) * η := by
  induction l with
  | nil => simp [L.dist_self]
  | cons i l ih =>
    have hi := hab i (by simp)
    have ht := ih (fun j hj => hab j (by simp [hj]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ L.dist (a * (b i * (l.map b).prod)) (b i * (a * (l.map b).prod)) +
          L.dist (b i * (a * (l.map b).prod)) (b i * ((l.map b).prod * a)) := by
        simpa only [mul_assoc] using L.dist_triangle (a * (b i * (l.map b).prod))
          (b i * (a * (l.map b).prod)) (b i * ((l.map b).prod * a))
      _ = L.dist (a * b i) (b i * a) + L.dist (a * (l.map b).prod) ((l.map b).prod * a) := by
        rw [← mul_assoc a, ← mul_assoc (b i) a, L.dist_mul_right, mul_assoc (b i) a, L.dist_mul_left]
      _ ≤ η + (l.length : ℝ) * η := add_le_add hi ht
      _ = _ := by ring

theorem residuePower_block_commute (a : G) (s : ZMod 5) (l : List ι)
    (b : ι → G) (v : ι → ZMod 5) (δ : ℝ) (hδ : 0 ≤ δ)
    (hab : ∀ i ∈ l, L.dist (a * b i) (b i * a) ≤ δ) :
    L.dist (residuePower a s * residueBlock l b v)
      (residueBlock l b v * residuePower a s) ≤ 16 * l.length * δ := by
  have he := L.commute_list_product (residuePower a s) l
    (fun i => residuePower (b i) (v i)) (16 * δ)
    (fun i hi => L.residuePower_commute a (b i) s (v i) δ hδ (hab i hi))
  convert he using 1 <;> first | rfl | ring

theorem residueBlocks_commute (l : List ι) (k : List ι)
    (a b : ι → G) (v w : ι → ZMod 5) (δ : ℝ) (hδ : 0 ≤ δ)
    (hab : ∀ i ∈ l, ∀ j ∈ k, L.dist (a i * b j) (b j * a i) ≤ δ) :
    L.dist (residueBlock l a v * residueBlock k b w)
      (residueBlock k b w * residueBlock l a v) ≤ 16 * l.length * k.length * δ := by
  rw [L.dist_comm]
  have he := L.commute_list_product (residueBlock k b w) l
    (fun i => residuePower (a i) (v i)) (16 * k.length * δ) (by
      intro i hi
      rw [L.dist_comm]
      exact L.residuePower_block_commute (a i) (v i) k b w δ hδ (hab i hi))
  convert he using 1 <;> first | rfl | ring

/-- Multiply two residue blocks termwise, bounding the commutation and
fifth-power errors by a quadratic function of the block length. -/
theorem residueBlock_add (l : List ι) (a : ι → G) (v w : ι → ZMod 5)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ l, L.value (a i ^ 5) ≤ δ)
    (hc : ∀ i ∈ l, ∀ j ∈ l, L.dist (a i * a j) (a j * a i) ≤ δ) :
    L.dist (residueBlock l a v * residueBlock l a w)
      (residueBlock l a (fun i => v i + w i)) ≤
        (16 * (l.length : ℝ)^2 + l.length) * δ := by
  induction l with
  | nil => simp [L.dist_self]
  | cons i l ih =>
    have ht := ih (fun j hj => ha j (by simp [hj]))
      (fun j hj k hk => hc j (by simp [hj]) k (by simp [hk]))
    have hp := L.residuePower_add (a i) (v i) (w i) δ hδ (ha i (by simp))
    have hm := L.residuePower_block_commute (a i) (w i) l a v δ hδ
      (fun j hj => hc i (by simp) j (by simp [hj]))
    rw [L.dist_comm] at hm
    simp only [residueBlock_cons]
    have hmove : L.dist
        ((residuePower (a i) (v i) * residueBlock l a v) *
          (residuePower (a i) (w i) * residueBlock l a w))
        ((residuePower (a i) (v i) * residuePower (a i) (w i)) *
          (residueBlock l a v * residueBlock l a w)) ≤ 16 * l.length * δ := by
      have he := hm
      rw [← L.dist_mul_left (residuePower (a i) (v i)) _ _,
        ← L.dist_mul_right _ _ (residueBlock l a w)] at he
      simpa only [mul_assoc] using he
    have hmerge := (L.dist_mul_mul _ _ _ _).trans (add_le_add hp ht)
    have he := (L.dist_triangle _ _ _).trans (add_le_add hmove hmerge)
    refine he.trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hδ]

end PolyCounterexample.Certificate.InvariantLength
