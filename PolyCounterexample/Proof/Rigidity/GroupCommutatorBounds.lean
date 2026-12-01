module

public import PolyCounterexample.Proof.Rigidity.GroupWordBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Distance between the two products in a commutation relation. -/
def commDist (a b : G) : ℝ := L.dist (a*b) (b*a)

/-- Commutation distance equals the length of the group commutator. -/
theorem commDist_eq_value (a b : G) : L.commDist a b = L.value (a*b*a⁻¹*b⁻¹) := by
  unfold commDist dist
  congr 1
  group

/-- Commutation distance is symmetric. -/
theorem commDist_swap (a b : G) : L.commDist a b = L.commDist b a := L.dist_comm _ _

/-- Inverting the right argument preserves commutation distance. -/
theorem commDist_inv_right (a b : G) : L.commDist a b⁻¹ = L.commDist a b := by
  rw [L.commDist_eq_value]
  have hi : a*b⁻¹*a⁻¹*(b⁻¹)⁻¹ = b⁻¹*(b*a*b⁻¹*a⁻¹)*(b⁻¹)⁻¹ := by group
  rw [hi, L.conj, ← L.commDist_eq_value, L.commDist_swap]

/-- Inverting the left argument preserves commutation distance. -/
theorem commDist_inv_left (a b : G) : L.commDist a⁻¹ b = L.commDist a b := by
  rw [L.commDist_swap, L.commDist_inv_right, L.commDist_swap]

/-- Joint conjugation preserves commutation distance. -/
theorem commDist_conjugate (a b w : G) :
    L.commDist (w*a*w⁻¹) (w*b*w⁻¹) = L.commDist a b := by
  unfold commDist
  have h1 : (w*a*w⁻¹)*(w*b*w⁻¹) = w*(a*b)*w⁻¹ := by group
  have h2 : (w*b*w⁻¹)*(w*a*w⁻¹) = w*(b*a)*w⁻¹ := by group
  rw [h1, h2, L.dist_conjugate]

/-- Commutation distance is subadditive in a product on the right. -/
theorem commDist_mul_right (a b c : G) :
    L.commDist a (b*c) ≤ L.commDist a b + L.commDist a c := by
  have he := L.dist_triangle (a*b*c) (b*a*c) (b*c*a)
  rw [L.dist_mul_right] at he
  have hi : L.dist (b*a*c) (b*c*a) = L.dist (a*c) (c*a) := by
    simp only [mul_assoc, L.dist_mul_left]
  rw [hi] at he
  simpa only [commDist, mul_assoc] using he

/-- Commutation with a power costs at most the exponent times the generator bound. -/
theorem commDist_power_right (a b : G) (k : ℕ) : L.commDist a (b^k) ≤ k * L.commDist a b := by
  induction k with
  | zero => simp [commDist, L.dist_self]
  | succ k ih =>
    rw [pow_succ]
    have he := L.commDist_mul_right a (b^k) b
    push_cast
    linarith

/-- Commutation with a group commutator is bounded by the two input errors. -/
theorem commDist_group_commutator (a b c : G) :
    L.commDist a (b*c*b⁻¹*c⁻¹) ≤ 2*L.commDist a b + 2*L.commDist a c := by
  have h1 := L.commDist_mul_right a b c
  have h2 := L.commDist_mul_right a (b*c) b⁻¹
  have h3 := L.commDist_mul_right a (b*c*b⁻¹) c⁻¹
  rw [L.commDist_inv_right] at h2 h3
  linarith

/-- Perturbing the left argument adds twice its displacement. -/
theorem commDist_perturb_left (a b c : G) :
    L.commDist a c ≤ L.commDist b c + 2*L.dist a b := by
  have h1 := L.dist_triangle (a*c) (b*c) (c*b)
  have h2 := L.dist_triangle (a*c) (c*b) (c*a)
  rw [L.dist_mul_right] at h1
  rw [L.dist_mul_left, L.dist_comm b a] at h2
  change L.dist (a*c) (c*a) ≤ L.dist (b*c) (c*b) + 2*L.dist a b
  linarith

/-- Perturbing the right argument adds twice its displacement. -/
theorem commDist_perturb_right (a b c : G) :
    L.commDist a b ≤ L.commDist a c + 2*L.dist b c := by
  simpa only [L.commDist_swap] using L.commDist_perturb_left b c a

/-- Displacement under conjugation equals commutation distance. -/
theorem conjugate_displacement (a w : G) : L.dist (w*a*w⁻¹) a = L.commDist w a := by
  have he := L.dist_mul_right (w*a*w⁻¹) a w
  simpa only [inv_mul_cancel_right, commDist] using he.symm

/-- Conjugation and inverse conjugation give the same displacement. -/
theorem inverse_conjugate_displacement (a w : G) :
    L.dist (w⁻¹*a*w) a = L.dist (w*a*w⁻¹) a := by
  have he := L.conjugate_displacement a w⁻¹
  rw [inv_inv, L.commDist_inv_left, ← L.conjugate_displacement] at he
  exact he

/-- Conjugating the left argument moves conjugation to the right argument. -/
theorem commDist_conjugate_left (a b w : G) :
    L.commDist (w*a*w⁻¹) b = L.commDist a (w⁻¹*b*w) := by
  have he := L.commDist_conjugate a (w⁻¹*b*w) w
  have hi : w*(w⁻¹*b*w)*w⁻¹ = b := by group
  rw [hi] at he
  exact he

/-- A conjugated left argument adds twice the conjugator commutation error. -/
theorem commDist_conjugate_left_le (a b w : G) :
    L.commDist (w*a*w⁻¹) b ≤ L.commDist a b + 2*L.commDist w b := by
  rw [L.commDist_conjugate_left]
  have he := L.commDist_perturb_right a (w⁻¹*b*w) b
  rw [L.inverse_conjugate_displacement, L.conjugate_displacement] at he
  exact he

/-- The invariant-length form of the commutator transport estimate. -/
theorem commDist_transport (a b c : G) :
    L.commDist (a*c*a⁻¹*c⁻¹) b ≤ 2*L.commDist b c +
      2*L.commDist (a*b*a⁻¹*b⁻¹) a + L.commDist (a*b*a⁻¹*b⁻¹) c := by
  let q := a*b*a⁻¹*b⁻¹
  let C := a*c*a⁻¹
  have h1 := L.commDist_mul_right q a c
  have h2 := L.commDist_mul_right q (a*c) a⁻¹
  rw [L.commDist_inv_right] at h2
  have hC : L.commDist C q ≤ 2*L.commDist q a + L.commDist q c := by
    rw [L.commDist_swap C q]
    change L.commDist q (a*c*a⁻¹) ≤ _
    linarith
  have hprod := L.commDist_mul_right C q⁻¹ (q*b)
  rw [inv_mul_cancel_left, L.commDist_inv_right] at hprod
  have hconj : L.commDist C (q*b) = L.commDist c b := by
    have hi : q*b = a*b*a⁻¹ := by dsimp [q]; group
    rw [hi]
    exact L.commDist_conjugate c b a
  rw [hconj, L.commDist_swap C b, L.commDist_swap c b] at hprod
  have hlast := L.commDist_mul_right b C c⁻¹
  rw [L.commDist_inv_right] at hlast
  rw [L.commDist_swap]
  change L.commDist b (C*c⁻¹) ≤ _
  linarith

end PolyCounterexample.Certificate.InvariantLength
