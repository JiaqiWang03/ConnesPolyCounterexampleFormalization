module

public import PolyCounterexample.Proof.Certificates.QuarticExpression
public import PolyCounterexample.Proof.Certificates.QuarticData
import Mathlib.Tactic.Eval
meta import PolyCounterexample.Proof.Certificates.QuarticExpression
meta import PolyCounterexample.Spec.Quartic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

local instance : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Materialize intermediate sums without trusting the evaluator: each proposed
-- table is independently related to the previous one by a kernel proof.
private def contributions := quadraticEquations.map majorantExpr

private def expand (ps : List Expr) (tail : Raw) : Raw :=
  ps.foldr (fun e acc ↦ add e.raw acc) tail

private theorem sum_raw (ps : List Expr) :
    (Expr.sum ps).raw = expand ps (.constant 0 : Expr).raw := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact congrArg (add _) ih

private def expandBlock (n : Nat) (tail : Raw) := expand ((contributions.drop n).take 1) tail

private def encode (r : Raw) := r.map fun (w, c) ↦ (w.toList, c.re, c.im)

private def decode (r : List (List (Fin 37) × ℤ × ℤ)) : Raw :=
  r.map fun (w, a, b) ↦ (FreeMonoid.ofList w, ⟨a, b⟩)

private def suffix (n : Nat) := expand (contributions.drop n) (.constant 0 : Expr).raw

private theorem step (n : Nat) (v w : Raw) (tail : suffix (n + 1) = v)
    (checked : expandBlock n v = w) : suffix n = w := by
  have split := congrArg (fun xs ↦ expand xs (.constant 0 : Expr).raw)
    (List.take_append_drop 1 (contributions.drop n)).symm
  simp only [expand, List.foldr_append, List.drop_drop] at split
  exact split.trans ((congrArg (expandBlock n) tail).trans checked)

-- Each compiled snapshot is only a proposed table; its equality is checked
-- before the snapshot may be used as the input to the next addition.
private def table31 : Raw := []
private theorem proof31 : suffix 31 = table31 := rfl

open Lean Elab Command in
run_cmd
  for i in (List.range 31).reverse do
    let n := Syntax.mkNumLit (toString i)
    let name (s : String) (k : Nat) := mkIdent (Name.mkSimple (s ++ toString k))
    let prev := name "table" (i+1)
    let ih := name "proof" (i+1)
    let out := name "table" i
    let thm := name "proof" i
    elabCommand (← `(private def $out : Raw := decode (eval% encode (expandBlock $n $prev))))
    elabCommand (← `(private theorem $thm : suffix $n = $out :=
      step $n $prev $out $ih (by decide +kernel)))

private theorem sum_checked : (Expr.sum contributions).raw = table0 :=
  (sum_raw _).trans proof0

theorem q14_raw_checked : q14Expr.raw = q14Data := by
  change add (add (add (Expr.sum contributions).raw _) _) _ = q14Data
  rw [sum_checked]
  decide +kernel

theorem base_raw_checked : baseExpr.raw = baseData := by decide +kernel

/-- The exported sparse data denotes the quartic sum-of-squares certificate. -/
theorem q14_expansion : denote q14Data = q14 := by
  rw [← q14_raw_checked,Expr.raw_sound,q14Expr_sound]

/-- The exported sparse data denotes the base polynomial. -/
theorem base_expansion : denote baseData = -1+quarticSignal+star quarticSignal := by
  rw [← base_raw_checked,Expr.raw_sound,baseExpr_sound]

end PolyCounterexample.Quartic.Certificate
