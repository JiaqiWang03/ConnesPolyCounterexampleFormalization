module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Basic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

/-- A sparse rational polynomial on raw certificate words. -/
abbrev RawPoly := List (RawWord × ℚ)

/-- Insert a coefficient into normalized sparse data, combining equal words and cancelling zeros. -/
def RawPoly.insert (w : RawWord) (c : ℚ) : RawPoly → RawPoly
  | [] => if c = 0 then [] else [(w, c)]
  | (v, d) :: p =>
      if w = v then
        if c + d = 0 then p else (v, c + d) :: p
      else if w < v then
        if c = 0 then (v, d) :: p else (w, c) :: (v, d) :: p
      else
        (v, d) :: RawPoly.insert w c p

/-- Sort sparse data, combine duplicate words, and remove zero coefficients. -/
def RawPoly.normalize : RawPoly → RawPoly
  | [] => []
  | (w, c) :: p => RawPoly.insert w c (RawPoly.normalize p)

/-- Merge two normalized sparse polynomials while preserving normalization. -/
def RawPoly.merge : RawPoly → RawPoly → RawPoly
  | [], q => q
  | p, [] => p
  | (u, c) :: p, (v, d) :: q =>
      if u = v then
        if c + d = 0 then RawPoly.merge p q else (v, c + d) :: RawPoly.merge p q
      else if u < v then
        (u, c) :: RawPoly.merge p ((v, d) :: q)
      else
        (v, d) :: RawPoly.merge ((u, c) :: p) q

def RawPoly.mergeAll : List RawPoly → RawPoly
  | [] => []
  | p :: ps => RawPoly.merge p (RawPoly.mergeAll ps)

def RawPoly.scale (c : ℚ) (p : RawPoly) : RawPoly :=
  p.map fun (w, d) ↦ (w, c * d)

def RawPoly.product (p q : RawPoly) : RawPoly :=
  p.flatMap fun (u, c) ↦ q.map fun (v, d) ↦ ((u ++ v).reduce, c * d)

/-- Evaluate a raw polynomial in the certificate ring. -/
noncomputable def RawPoly.eval (p : RawPoly) : CertificateRing :=
  (p.map fun (w, c) ↦ MonoidAlgebra.single w.toGroup c).sum

def RawPoly.ofFactor (q : RawSquare) : RawPoly :=
  q.terms.map fun (w, c) ↦ (w, (c : ℚ))

def RawPoly.adjointFactor (q : RawSquare) : RawPoly :=
  q.terms.map fun (w, c) ↦ (w.inverse, (c : ℚ))

def RawPoly.square (q : RawSquare) : RawPoly :=
  RawPoly.normalize (RawPoly.product (RawPoly.adjointFactor q) (RawPoly.ofFactor q))

/-- Compute a raw certificate square and apply its rational weight. -/
def RawPoly.weightedSquare (q : RawSquare) : RawPoly :=
  RawPoly.scale q.weight (RawPoly.square q)

noncomputable def ratFactor (q : CertificateWord →₀ ℤ) : CertificateRing :=
  q.sum fun w c ↦ MonoidAlgebra.single w (c : ℚ)

noncomputable def adjointFactor (q : CertificateWord →₀ ℤ) : CertificateRing :=
  q.sum fun w c ↦ MonoidAlgebra.single w⁻¹ (c : ℚ)

@[simp] theorem ratFactor_add (p q : CertificateWord →₀ ℤ) :
    ratFactor (p + q) = ratFactor p + ratFactor q := by
  exact Finsupp.sum_add_index' (by simp) (by simp [MonoidAlgebra.single_add])

@[simp] theorem adjointFactor_add (p q : CertificateWord →₀ ℤ) :
    adjointFactor (p + q) = adjointFactor p + adjointFactor q := by
  exact Finsupp.sum_add_index' (by simp) (by simp [MonoidAlgebra.single_add])

@[simp] theorem ratFactor_single (w : CertificateWord) (c : ℤ) :
    ratFactor (Finsupp.single w c) = MonoidAlgebra.single w (c : ℚ) := by
  exact Finsupp.sum_single_index (by simp)

@[simp] theorem adjointFactor_single (w : CertificateWord) (c : ℤ) :
    adjointFactor (Finsupp.single w c) = MonoidAlgebra.single w⁻¹ (c : ℚ) := by
  exact Finsupp.sum_single_index (by simp)

theorem certificateSquare_eq_adjoint_mul (q : CertificateWord →₀ ℤ) :
    certificateSquare q = adjointFactor q * ratFactor q := by
  classical
  unfold adjointFactor ratFactor
  rw [Finsupp.sum_mul]
  simp_rw [Finsupp.mul_sum, MonoidAlgebra.single_mul_single]
  simp [certificateSquare, Finsupp.sum]

@[simp] theorem ratFactor_rawSquare (q : RawSquare) :
    ratFactor q.factor = RawPoly.eval (RawPoly.ofFactor q) := by
  simp only [RawSquare.factor, RawPoly.ofFactor, RawPoly.eval]
  induction q.terms with
  | nil => rfl
  | cons head p ih =>
      rcases head with ⟨w, c⟩
      simp only [List.map_cons, List.sum_cons, ratFactor_add, ratFactor_single]
      exact congrArg (MonoidAlgebra.single w.toGroup (c : ℚ) + ·) ih

@[simp] theorem adjointFactor_rawSquare (q : RawSquare) :
    adjointFactor q.factor = RawPoly.eval (RawPoly.adjointFactor q) := by
  simp only [RawSquare.factor, RawPoly.adjointFactor, RawPoly.eval]
  induction q.terms with
  | nil => rfl
  | cons head p ih =>
      rcases head with ⟨w, c⟩
      simp only [List.map_cons, List.sum_cons, adjointFactor_add, adjointFactor_single]
      simpa only [RawWord.toGroup_inverse] using
        congrArg (MonoidAlgebra.single w.toGroup⁻¹ (c : ℚ) + ·) ih

theorem RawPoly.eval_append (p q : RawPoly) :
    RawPoly.eval (p ++ q) = RawPoly.eval p + RawPoly.eval q := by
  simp [RawPoly.eval, List.sum_append]

theorem RawPoly.eval_insert (w : RawWord) (c : ℚ) (p : RawPoly) :
    RawPoly.eval (RawPoly.insert w c p) = MonoidAlgebra.single w.toGroup c + RawPoly.eval p := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [RawPoly.insert, RawPoly.eval, h]
  | cons head p ih =>
      rcases head with ⟨v, d⟩
      simp only [RawPoly.insert]
      split_ifs with h h' h''
      · subst v
        change RawPoly.eval p = MonoidAlgebra.single w.toGroup c +
          (MonoidAlgebra.single w.toGroup d + RawPoly.eval p)
        rw [← add_assoc, ← MonoidAlgebra.single_add, h']
        simp
      · subst v
        change MonoidAlgebra.single w.toGroup (c + d) + RawPoly.eval p =
          MonoidAlgebra.single w.toGroup c + (MonoidAlgebra.single w.toGroup d + RawPoly.eval p)
        rw [← add_assoc, ← MonoidAlgebra.single_add]
      · subst c
        simp [RawPoly.eval]
      · change MonoidAlgebra.single w.toGroup c +
            (MonoidAlgebra.single v.toGroup d + RawPoly.eval p) =
          MonoidAlgebra.single w.toGroup c + (MonoidAlgebra.single v.toGroup d + RawPoly.eval p)
        rfl
      · change MonoidAlgebra.single v.toGroup d + RawPoly.eval (RawPoly.insert w c p) =
          MonoidAlgebra.single w.toGroup c + (MonoidAlgebra.single v.toGroup d + RawPoly.eval p)
        rw [ih]
        abel

theorem RawPoly.eval_normalize (p : RawPoly) :
    RawPoly.eval p.normalize = RawPoly.eval p := by
  induction p with
  | nil => rfl
  | cons head p ih =>
      rcases head with ⟨w, c⟩
      change RawPoly.eval (RawPoly.insert w c (RawPoly.normalize p)) =
        MonoidAlgebra.single w.toGroup c + RawPoly.eval p
      rw [RawPoly.eval_insert, ih]

/-- Merging sparse polynomials implements addition of their evaluations. -/
theorem RawPoly.eval_merge (p q : RawPoly) :
    RawPoly.eval (RawPoly.merge p q) = RawPoly.eval p + RawPoly.eval q := by
  induction p, q using RawPoly.merge.induct with
  | case1 q => simp [RawPoly.merge, RawPoly.eval]
  | case2 p hp =>
      cases p with
      | nil => exact (hp rfl).elim
      | cons head p => simp [RawPoly.merge, RawPoly.eval]
  | case3 c p v d q h ih =>
      simp only [RawPoly.merge, if_pos h]
      change RawPoly.eval (RawPoly.merge p q) =
        (MonoidAlgebra.single v.toGroup c + RawPoly.eval p) +
          (MonoidAlgebra.single v.toGroup d + RawPoly.eval q)
      rw [ih]
      calc
        RawPoly.eval p + RawPoly.eval q =
            (MonoidAlgebra.single v.toGroup c + MonoidAlgebra.single v.toGroup d) +
              (RawPoly.eval p + RawPoly.eval q) := by
          rw [← MonoidAlgebra.single_add, h, MonoidAlgebra.single_zero, zero_add]
        _ = _ := by abel
  | case4 c p v d q h ih =>
      simp only [RawPoly.merge, if_neg h]
      change MonoidAlgebra.single v.toGroup (c + d) + RawPoly.eval (RawPoly.merge p q) =
        (MonoidAlgebra.single v.toGroup c + RawPoly.eval p) +
          (MonoidAlgebra.single v.toGroup d + RawPoly.eval q)
      rw [ih, MonoidAlgebra.single_add]
      abel
  | case5 u c p v d q h hlt ih =>
      simp only [RawPoly.merge, if_neg h, if_pos hlt]
      change MonoidAlgebra.single u.toGroup c +
          RawPoly.eval (RawPoly.merge p ((v, d) :: q)) =
        (MonoidAlgebra.single u.toGroup c + RawPoly.eval p) +
          (MonoidAlgebra.single v.toGroup d + RawPoly.eval q)
      change RawPoly.eval (RawPoly.merge p ((v, d) :: q)) = RawPoly.eval p +
        (MonoidAlgebra.single v.toGroup d + RawPoly.eval q) at ih
      rw [ih]
      abel
  | case6 u c p v d q h hlt ih =>
      simp only [RawPoly.merge, if_neg h, if_neg hlt]
      change MonoidAlgebra.single v.toGroup d +
          RawPoly.eval (RawPoly.merge ((u, c) :: p) q) =
        (MonoidAlgebra.single u.toGroup c + RawPoly.eval p) +
          (MonoidAlgebra.single v.toGroup d + RawPoly.eval q)
      change RawPoly.eval (RawPoly.merge ((u, c) :: p) q) =
        (MonoidAlgebra.single u.toGroup c + RawPoly.eval p) + RawPoly.eval q at ih
      rw [ih]
      abel

theorem RawPoly.eval_mergeAll (ps : List RawPoly) :
    RawPoly.eval (RawPoly.mergeAll ps) = (ps.map RawPoly.eval).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change RawPoly.eval (RawPoly.merge p (RawPoly.mergeAll ps)) =
        RawPoly.eval p + (ps.map RawPoly.eval).sum
      rw [RawPoly.eval_merge, ih]

theorem RawPoly.eval_scale (c : ℚ) (p : RawPoly) :
    RawPoly.eval (RawPoly.scale c p) = c • RawPoly.eval p := by
  induction p with
  | nil => simp [RawPoly.scale, RawPoly.eval]
  | cons head p ih =>
      rcases head with ⟨w, d⟩
      change MonoidAlgebra.single w.toGroup (c * d) + RawPoly.eval (RawPoly.scale c p) =
        c • (MonoidAlgebra.single w.toGroup d + RawPoly.eval p)
      rw [ih, smul_add, MonoidAlgebra.smul_single']

theorem RawPoly.eval_product_left (u : RawWord) (c : ℚ) (q : RawPoly) :
    RawPoly.eval (q.map fun (v, d) ↦ ((u ++ v).reduce, c * d)) =
      MonoidAlgebra.single u.toGroup c * RawPoly.eval q := by
  induction q with
  | nil => simp [RawPoly.eval]
  | cons head q ih =>
      rcases head with ⟨v, d⟩
      change MonoidAlgebra.single (u ++ v).reduce.toGroup (c * d) +
          RawPoly.eval (q.map fun (v, d) ↦ ((u ++ v).reduce, c * d)) =
        MonoidAlgebra.single u.toGroup c * (MonoidAlgebra.single v.toGroup d + RawPoly.eval q)
      rw [ih, mul_add, RawWord.toGroup_reduce, RawWord.toGroup_append,
        ← MonoidAlgebra.single_mul_single]

theorem RawPoly.eval_product (p q : RawPoly) :
    RawPoly.eval (RawPoly.product p q) = RawPoly.eval p * RawPoly.eval q := by
  induction p with
  | nil => simp [RawPoly.product, RawPoly.eval]
  | cons head p ih =>
      rcases head with ⟨u, c⟩
      simp only [RawPoly.product, List.flatMap_cons]
      rw [RawPoly.eval_append, RawPoly.eval_product_left]
      change MonoidAlgebra.single u.toGroup c * RawPoly.eval q +
          RawPoly.eval (RawPoly.product p q) =
        (MonoidAlgebra.single u.toGroup c + RawPoly.eval p) * RawPoly.eval q
      rw [ih, add_mul]

/-- Evaluating a computed weighted square gives the raw square's semantics. -/
theorem RawSquare.square_semantics (q : RawSquare) :
    RawPoly.eval (RawPoly.weightedSquare q) = q.semantics := by
  rw [RawPoly.weightedSquare, RawPoly.eval_scale, RawPoly.square, RawPoly.eval_normalize,
    RawPoly.eval_product, ← ratFactor_rawSquare, ← adjointFactor_rawSquare,
    ← certificateSquare_eq_adjoint_mul]
  rfl

end PolyCounterexample.Blueprint.ShortWitness
