module

public import PolyCounterexample.Spec.Quartic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

/-- A sparse polynomial represented by word-coefficient pairs with Gaussian integer coefficients. -/
abbrev Raw := List (MultiWord 37 × GaussianInt)
local instance : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

/-- A terminating exact sparse normalizer; all of its outputs have a checked denotation. -/
def insert (w : MultiWord 37) (c : GaussianInt) : Raw → Raw
  | [] => if c = 0 then [] else [(w,c)]
  | (v,d)::ps =>
    if c = 0 then (v,d)::ps
    else if w = v then if c+d = 0 then ps else (v,c+d)::ps
    else if compare w.toList v.toList = .lt then (w,c)::(v,d)::ps
    else (v,d)::insert w c ps

/-- Combine duplicate words, remove zero coefficients, and sort sparse data. -/
def normalize : Raw → Raw
  | [] => []
  | (w,c)::ps => insert w c (normalize ps)

/-- Add two sparse polynomials and normalize the result. -/
def add (p q : Raw) : Raw := normalize (p++q)

/-- Multiply two sparse polynomials and normalize the result. -/
def mul (p q : Raw) : Raw := normalize (p.flatMap (fun wc => q.map (fun vd => (wc.1*vd.1,wc.2*vd.2))))

/-- Apply the adjoint to every word and coefficient. -/
def adj (p : Raw) : Raw := normalize (p.map (fun wc => (star wc.1,star wc.2)))

/-- Scale all coefficients by an integer and normalize the result. -/
def scale (m : ℤ) (p : Raw) : Raw := normalize (p.map (fun wc => (wc.1,m*wc.2)))

/-- Interpret sparse coefficient data as a polynomial. -/
noncomputable def denote (p : Raw) : Polynomial37 :=
  (p.map (fun wc => MonoidAlgebra.single wc.1 wc.2)).sum

@[simp] theorem denote_nil : denote [] = 0 := rfl
@[simp] theorem denote_cons (w : MultiWord 37) (c : GaussianInt) (p : Raw) :
    denote ((w,c)::p) = MonoidAlgebra.single w c+denote p := rfl

@[simp] theorem denote_append (p q : Raw) : denote (p++q) = denote p+denote q := by
  simp only [denote,List.map_append,List.sum_append]

theorem insert_sound (w : MultiWord 37) (c : GaussianInt) (p : Raw) :
    denote (insert w c p) = MonoidAlgebra.single w c+denote p := by
  induction p with
  | nil =>
    by_cases hc : c = 0 <;> simp [insert,hc,denote]
  | cons vd ps ih =>
    obtain ⟨v,d⟩ := vd
    by_cases hc : c = 0
    · simp [insert,hc]
    by_cases hw : w = v
    · subst w
      by_cases hz : c+d = 0
      · simp only [insert,ite_eq_right hc,ite_true,ite_eq_left hz,denote_cons]
        rw [← add_assoc,← MonoidAlgebra.single_add,hz,MonoidAlgebra.single_zero,zero_add]
      · simp only [insert,ite_eq_right hc,ite_true,ite_eq_right hz,denote_cons,MonoidAlgebra.single_add,add_assoc]
    · simp only [insert,ite_eq_right hc,ite_eq_right hw]
      split <;> simp only [denote_cons,ih] <;> abel

/-- Normalization preserves the denoted polynomial. -/
theorem normalize_sound (p : Raw) : denote (normalize p) = denote p := by
  induction p with
  | nil => rfl
  | cons wc ps ih => rw [normalize,insert_sound,ih]; rfl

theorem add_sound (p q : Raw) : denote (add p q) = denote p+denote q := by
  rw [add,normalize_sound,denote_append]

theorem mul_single_sound (w : MultiWord 37) (c : GaussianInt) (q : Raw) :
    denote (q.map (fun vd => (w*vd.1,c*vd.2))) = MonoidAlgebra.single w c*denote q := by
  induction q with
  | nil => simp
  | cons vd qs ih =>
    obtain ⟨v,d⟩ := vd
    simp only [List.map_cons,denote_cons,ih,mul_add,MonoidAlgebra.single_mul_single]

/-- Sparse multiplication implements multiplication of denoted polynomials. -/
theorem mul_sound (p q : Raw) : denote (mul p q) = denote p*denote q := by
  rw [mul,normalize_sound]
  induction p with
  | nil => simp
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    simp only [List.flatMap_cons,denote_append,mul_single_sound,ih,denote_cons,add_mul]

theorem adj_sound (p : Raw) : denote (adj p) = star (denote p) := by
  rw [adj,normalize_sound]
  induction p with
  | nil => simp
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    simp only [List.map_cons,denote_cons,ih,star_add]
    congr 1
    exact (multiAdjoint_single w c).symm

theorem scale_sound (m : ℤ) (p : Raw) : denote (scale m p) = m • denote p := by
  rw [scale,normalize_sound]
  induction p with
  | nil => simp
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    simp only [List.map_cons,denote_cons,ih,smul_add,MonoidAlgebra.smul_single,zsmul_eq_mul]

end PolyCounterexample.Quartic.Certificate
