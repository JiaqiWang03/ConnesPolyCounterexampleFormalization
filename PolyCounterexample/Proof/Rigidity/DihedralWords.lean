module

public import PolyCounterexample.Proof.Rigidity.RecoverySymmetries
public import PolyCounterexample.Proof.Rigidity.FullRelations
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Rigidity.DihedralWords

open ThomGame.Word

/-- Signed words in the three dihedral generators. -/
abbrev SignedWord := ThomGame.Word (Fin 3)

/-- Letters 0,1,2 stand for a,r,q. -/
def substitution {G : Type*} [Group G] (a r q : G) : Fin 3 → G := ![a,r,q]

/-- The six action generators as words in `a`, `r`, and `q`. -/
def actionWord : Fin 6 → SignedWord :=
  ![[(0,true)], [(2,true),(0,true),(2,true)],
    [(1,true),(2,true),(0,true),(2,true),(1,false)],
    [(1,true),(0,true),(1,false)], [(1,false),(0,true),(1,true)],
    [(1,false),(2,true),(0,true),(2,true),(1,true)]]

/-- Expand an integer-relation word into the three dihedral generators. -/
def expand (w : IntegerRelations.SignedWord) : SignedWord :=
  w.flatMap (fun p => if p.2 then actionWord p.1 else inverse (actionWord p.1))

/-- The three seed relations used for exact dihedral recovery. -/
def seed (i : Fin 3) : SignedWord :=
  ![commutator (actionWord 0) (actionWord 1),
    commutator (actionWord 1) (actionWord 3),
    equation (actionWord 0 ++ actionWord 3) (actionWord 1 ++ actionWord 3 ++ actionWord 0)] i

/-- Evaluation commutes with expansion of action generators into dihedral words. -/
theorem eval_expand {G : Type*} [Group G] (U : Fin 3 → G) (w : IntegerRelations.SignedWord) :
    eval U (expand w) = eval (fun i => eval U (actionWord i)) w := by
  induction w with
  | nil => simp [expand]
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    cases b with
    | false =>
      change eval U (inverse (actionWord i) ++ expand w) = _
      rw [eval_append, eval_inverse, ih]
      simp [eval, FreeGroup.lift_mk]
    | true =>
      change eval U (actionWord i ++ expand w) = _
      rw [eval_append, ih]
      simp [eval, FreeGroup.lift_mk]

/-- Left-hand sides of the six dihedral rewriting rules. -/
def left : Fin 6 → SignedWord :=
  ![[(2,false)], [(1,true),(1,true)], [(1,false),(1,false)],
    [(2,true),(1,true)], [(2,true),(1,false)], [(2,true),(2,true)]]

/-- Right-hand sides of the six dihedral rewriting rules. -/
def right : Fin 6 → SignedWord :=
  ![[(2,true)], [(1,false)], [(1,true)],
    [(1,false),(2,true)], [(1,true),(2,true)], []]

/-- Each dihedral rewriting rule is sound under the order and reflection relations. -/
theorem rule_sound {G : Type*} [Group G] (a r q : G)
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (i : Fin 6) :
    eval (substitution a r q) (left i) = eval (substitution a r q) (right i) := by
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hrr := square_eq_inverse hr
  have hii : r⁻¹*r⁻¹ = r := by rw [← mul_inv_rev, hrr, inv_inv]
  have h1 : q*r = r⁻¹*q := by
    calc
      _ = (q*r*q)*q⁻¹ := by group
      _ = _ := by rw [hqr, hqi]
  have h2 : q*r⁻¹ = r*q := by
    have he := congrArg Inv.inv hqr
    have he' : q*r⁻¹*q = r := by simpa only [mul_inv_rev, hqi, inv_inv, mul_assoc] using he
    calc
      _ = (q*r⁻¹*q)*q⁻¹ := by group
      _ = _ := by rw [he', hqi]
  fin_cases i <;> simp [left, right, eval, FreeGroup.lift_mk, substitution, hqi, hrr, hii, h1, h2, hq]

/-- Apply one dihedral rewriting rule at a specified position and reduce the result. -/
def replaceAt (i : Fin 6) (pos : ℕ) (w : SignedWord) : SignedWord :=
  FreeGroup.reduce (w.take pos ++ right i ++ w.drop (pos + (left i).length))

/-- A matched dihedral rewriting step preserves evaluation. -/
theorem step_sound {G : Type*} [Group G] (a r q : G)
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹)
    (i : Fin 6) (pos : ℕ) (w w' : SignedWord)
    (hm : (w.drop pos).take (left i).length = left i) (hw : replaceAt i pos w = w') :
    eval (substitution a r q) w = eval (substitution a r q) w' := by
  let U := substitution a r q
  have hword : w.take pos ++ left i ++ w.drop (pos + (left i).length) = w := by
    calc
      _ = w.take pos ++ (w.drop pos).take (left i).length ++ (w.drop pos).drop (left i).length := by
        rw [hm, List.drop_drop]
      _ = w := by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [← hw, replaceAt, eval_reduce, eval_append, eval_append, ← rule_sound a r q hr hq hqr i,
    ← eval_append, ← eval_append, hword]

end PolyCounterexample.Rigidity.DihedralWords
