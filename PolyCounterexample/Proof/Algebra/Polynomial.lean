module

public import PolyCounterexample.Spec.Polynomial
public import PolyCounterexample.Proof.Algebra.Words
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The certified scaling parameter `M` is positive. -/
theorem M_pos : 0 < M := by
  unfold M
  positivity

/-- The coefficient of an adjoint is the starred coefficient at the reversed word. -/
@[simp] theorem adjoint_coeff {R : Type*} [Semiring R] [StarRing R]
    (p : NCPolynomial R) (w : Word) : (adjoint p).coeff w = star (p.coeff (star w)) := rfl

/-- The integral polynomial adjoint preserves addition. -/
theorem adjoint_add (p q : NCPolynomial ℤ) : adjoint (p + q) = adjoint p + adjoint q := by
  ext w
  simp [MonoidAlgebra.coeff_add]

/-- The integral polynomial adjoint preserves negation. -/
theorem adjoint_neg (p : NCPolynomial ℤ) : adjoint (-p) = -adjoint p := by
  ext w
  simp [MonoidAlgebra.coeff_neg]

/-- The integral polynomial adjoint preserves subtraction. -/
theorem adjoint_sub (p q : NCPolynomial ℤ) : adjoint (p - q) = adjoint p - adjoint q := by
  simp [sub_eq_add_neg, adjoint_add, adjoint_neg]

/-- The integral polynomial adjoint commutes with integer scalar multiplication. -/
theorem adjoint_smul (m : ℤ) (p : NCPolynomial ℤ) : adjoint (m • p) = m • adjoint p := by
  ext w
  simp only [adjoint_coeff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, star_trivial]

/-- The adjoint of an integral monomial is the monomial at the reversed word. -/
theorem adjoint_monomial (w : Word) (c : ℤ) : adjoint (monomial w c) = monomial (star w) c := by
  ext v
  simp only [adjoint_coeff, monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply, star_trivial]
  congr 1
  exact propext (by constructor <;> intro h <;> simpa using congrArg star h)

/-- Natural-number constants are fixed by the integral polynomial adjoint. -/
theorem adjoint_natCast (n : ℕ) : adjoint (n : NCPolynomial ℤ) = n := by
  have h : (n : NCPolynomial ℤ) = monomial 1 n := rfl
  rw [h, adjoint_monomial, star_one]

/-- The integral polynomial adjoint preserves zero. -/
@[simp] theorem adjoint_zero : adjoint (0 : NCPolynomial ℤ) = 0 := by
  simpa only [Nat.cast_zero] using adjoint_natCast 0

/-- The integral polynomial adjoint preserves one. -/
@[simp] theorem adjoint_one : adjoint (1 : NCPolynomial ℤ) = 1 := by
  simpa only [Nat.cast_one] using adjoint_natCast 1

/-- The integral polynomial adjoint preserves the numeral two. -/
@[simp] theorem adjoint_two : adjoint (2 : NCPolynomial ℤ) = 2 := by
  simpa only [Nat.cast_ofNat] using adjoint_natCast 2

/-- The integral polynomial adjoint commutes with list sums. -/
theorem adjoint_list_sum (ps : List (NCPolynomial ℤ)) :
    adjoint ps.sum = (ps.map adjoint).sum := by
  induction ps with
  | nil => simpa only [List.sum_nil, List.map_nil] using adjoint_zero
  | cons p ps ih => simpa [adjoint_add] using congrArg (fun q => adjoint p + q) ih

/-- Every word penalty is Hermitian. -/
theorem penalty_hermitian (w : Word) :
    adjoint ((2 : NCPolynomial ℤ) - monomial w 1 - monomial (star w) 1) =
      2 - monomial w 1 - monomial (star w) 1 := by
  simp only [adjoint_sub, adjoint_two, adjoint_monomial, star_star]
  abel

/-- The fixed noncommutative polynomial is Hermitian. -/
theorem polynomial_hermitian (m : ℤ) : IsHermitian (polynomial m) := by
  unfold IsHermitian polynomial
  simp only [adjoint_add, adjoint_neg, adjoint_one, adjoint_monomial,
    star_star, adjoint_smul, adjoint_list_sum, List.map_map, Function.comp_def,
    penalty_hermitian]
  abel

/-- An integral monomial is its coefficient times the corresponding unit monomial. -/
theorem monomial_smul (w : Word) (c : ℤ) : monomial w c = c • monomial w 1 := by
  simp only [monomial, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The unit monomial at the empty word is the polynomial identity. -/
theorem monomial_one : monomial 1 1 = 1 := rfl

/-- A monomial at the empty word is its coefficient times the identity. -/
theorem monomial_constant (c : ℤ) : monomial 1 c = c • (1 : NCPolynomial ℤ) := by
  rw [monomial_smul, monomial_one]

/-- Negating a monomial coefficient negates its scalar-multiple representation. -/
theorem monomial_negative (w : Word) (m : ℤ) :
    monomial w (-m) = -(m • monomial w 1) := by
  rw [monomial_smul, neg_smul]

/-- Expands the fixed polynomial as the sum of its explicit certified terms. -/
theorem polynomial_eq_terms (m : ℤ) :
    polynomial m = ((terms m).map (fun wc => monomial wc.1 wc.2)).sum := by
  simp only [polynomial, terms, penaltyWords, List.flatMap_cons,
    List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, monomial_negative, monomial_constant]
  rw [show (2 : NCPolynomial ℤ) = (2 : ℤ) • (1 : NCPolynomial ℤ) by simp]
  module

/-- The keys of the explicit term list are exactly the declared support words. -/
theorem terms_keys (m : ℤ) : (terms m).map Prod.fst = supportWords := by
  simp [terms, supportWords, nonconstantWords, List.map_flatMap]

/-- The keys of the explicit term list are pairwise distinct. -/
theorem terms_nodup (m : ℤ) : ((terms m).map Prod.fst).Nodup := by
  rw [terms_keys]
  exact supportWords_nodup

/-- For positive scaling, every explicit term has nonzero coefficient. -/
theorem terms_nonzero (m : ℤ) (hm : 0 < m) : ∀ wc ∈ terms m, wc.2 ≠ 0 := by
  intro wc hw
  simp only [terms, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.not_mem_nil, or_false] at hw
  rcases hw with (h | h | h) | ⟨w, _, h | h⟩
  · subst wc; dsimp; omega
  · subst wc; norm_num
  · subst wc; norm_num
  · subst wc; dsimp; omega
  · subst wc; dsimp; omega

/-- A monomial sum with distinct keys and nonzero coefficients has the keys as its support. -/
theorem term_sum_support (ts : List (Word × ℤ))
    (hd : (ts.map Prod.fst).Nodup) (hn : ∀ wc ∈ ts, wc.2 ≠ 0) :
    (((ts.map (fun wc => monomial wc.1 wc.2)).sum).coeff).support =
      (ts.map Prod.fst).toFinset := by
  induction ts with
  | nil => simp
  | cons wc ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    have hc := hn wc (by simp)
    have ht := ih hd.2 (fun x hx => hn x (by simp [hx]))
    have hs : (monomial wc.1 wc.2).coeff.support = {wc.1} := by
      exact Finsupp.support_single _ hc
    have hdis : Disjoint (monomial wc.1 wc.2).coeff.support
        ((ts.map (fun wc => monomial wc.1 wc.2)).sum).coeff.support := by
      rw [hs, ht]
      simpa using hd.1
    rw [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add,
      Finsupp.support_add_eq hdis, hs, ht]
    simp

/-- For positive scaling, the fixed polynomial has exactly the declared support words. -/
theorem polynomial_support (m : ℤ) (hm : 0 < m) :
    (polynomial m).coeff.support = supportWords.toFinset := by
  rw [polynomial_eq_terms, term_sum_support _ (terms_nodup m) (terms_nonzero m hm), terms_keys]

/-- For positive scaling, the fixed polynomial has 33 support words. -/
theorem polynomial_support_card (m : ℤ) (hm : 0 < m) :
    (polynomial m).coeff.support.card = 33 := by
  rw [polynomial_support m hm, List.toFinset_card_of_nodup supportWords_nodup,
    supportWords_length]

set_option maxRecDepth 4096 in
/-- For positive scaling, the fixed polynomial has total degree 72. -/
theorem polynomial_degree (m : ℤ) (hm : 0 < m) : totalDegree (polynomial m) = 72 := by
  unfold totalDegree
  rw [polynomial_support m hm]
  decide

end PolyCounterexample
