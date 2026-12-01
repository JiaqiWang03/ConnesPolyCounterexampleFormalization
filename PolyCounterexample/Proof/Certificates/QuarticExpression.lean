module

public import PolyCounterexample.Proof.Certificates.QuarticSparse
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

/-- Syntax used only for exact coefficient certificates. -/
inductive Expr where
  | constant : GaussianInt → Expr
  | variable : Fin 37 → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | adj : Expr → Expr
  | scale : ℤ → Expr → Expr
  deriving DecidableEq

namespace Expr

/-- Interpret an expression in the polynomial ring. -/
noncomputable def eval : Expr → Polynomial37
  | .constant c => MonoidAlgebra.single 1 c
  | .variable j => T j
  | .add p q => eval p+eval q
  | .mul p q => eval p*eval q
  | .adj p => star (eval p)
  | .scale m p => m • eval p

/-- Expand an expression into exact sparse coefficient data. -/
def raw : Expr → Raw
  | .constant c => normalize [(1,c)]
  | .variable j => [(FreeMonoid.of j,1)]
  | .add p q => Certificate.add (raw p) (raw q)
  | .mul p q => Certificate.mul (raw p) (raw q)
  | .adj p => Certificate.adj (raw p)
  | .scale m p => Certificate.scale m (raw p)

/-- Sparse expansion agrees with expression evaluation. -/
theorem raw_sound (p : Expr) : denote p.raw = p.eval := by
  induction p with
  | constant c => simp [raw,normalize_sound,eval]
  | «variable» j => simp [raw,eval,T,multiVariable]
  | add p q hp hq => simp only [raw,add_sound,hp,hq,eval]
  | mul p q hp hq => simp only [raw,mul_sound,hp,hq,eval]
  | adj p hp => simp only [raw,adj_sound,hp,eval]
  | scale m p hp => simp only [raw,scale_sound,hp,eval]

def square (p : Expr) : Expr := .mul p p

def sub (p q : Expr) : Expr := .add p (.scale (-1) q)

def sum (ps : List Expr) : Expr := ps.foldr .add (.constant 0)

@[simp] theorem eval_square (p : Expr) : p.square.eval = p.eval^2 := by simp [square,eval,pow_two]
@[simp] theorem eval_sub (p q : Expr) : (p.sub q).eval = p.eval-q.eval := by simp [sub,eval,sub_eq_add_neg]
@[simp] theorem eval_sum (ps : List Expr) : (sum ps).eval = (ps.map eval).sum := by
  induction ps with
  | nil => simp [sum,eval]
  | cons p ps ih => simpa only [sum,List.foldr_cons,eval,List.map_cons,List.sum_cons] using congrArg (eval p+·) ih

end Expr

def coordinateExpr (j k : Fin 37) : Expr := .add (.variable j) (.mul (.constant imaginaryUnit) (.variable k))

def dictionaryExpr : Symbol → Expr :=
  ![coordinateExpr 0 1,coordinateExpr 2 3,coordinateExpr 4 5,coordinateExpr 6 7,
    coordinateExpr 8 9,coordinateExpr 10 11,coordinateExpr 12 13,coordinateExpr 14 15,
    coordinateExpr 16 17,coordinateExpr 18 19,coordinateExpr 20 21,coordinateExpr 22 23,
    coordinateExpr 24 25,coordinateExpr 26 27,coordinateExpr 28 29,
    .variable 30,.variable 31,.variable 32,.variable 33,.variable 34,.variable 35,.variable 36]

theorem coordinateExpr_sound (j k : Fin 37) : (coordinateExpr j k).eval = complexCoordinate j k := by
  simp [coordinateExpr,Expr.eval,complexCoordinate,T,multiVariable,
    MonoidAlgebra.single_mul_single,MonoidAlgebra.smul_single]

theorem dictionaryExpr_sound (j : Symbol) : (dictionaryExpr j).eval = dictionary j := by
  fin_cases j <;> first | exact coordinateExpr_sound _ _ | rfl

def letterExpr (l : Letter) : Expr := if l.2 then .adj (dictionaryExpr l.1) else dictionaryExpr l.1

def shortExpr : ShortWord → Expr
  | .one a => letterExpr a
  | .two a b => .mul (letterExpr a) (letterExpr b)

def normExpr : ShortWord → Expr
  | .one a => .scale 14 (.mul (.adj (letterExpr a)) (letterExpr a))
  | .two a b => .scale 7 (.add (.square (.mul (.adj (letterExpr a)) (letterExpr a)))
      (.square (.mul (.adj (letterExpr b)) (letterExpr b))))

def majorantExpr (LR : ShortWord × ShortWord) : Expr :=
  .sub (.add (normExpr LR.1) (normExpr LR.2)) (.scale 14
    (.add (.mul (.adj (shortExpr LR.1)) (shortExpr LR.2)) (.mul (.adj (shortExpr LR.2)) (shortExpr LR.1))))

def selectorExpr : Expr :=
  .sub (.add (.sub (.square (.variable 2)) (.scale 7 (.square (.variable 3))))
    (.scale 4 (.variable 2))) (.scale 5 (.variable 34))

def q14Expr : Expr :=
  .add (.add (.add (.sum (quadraticEquations.map majorantExpr)) (.scale 26 (.square selectorExpr)))
    (.scale 7 (.sum (penalizedSymbols.map (fun u =>
      .square (.sub (.constant 1) (.mul (.adj (dictionaryExpr u)) (dictionaryExpr u))))))))
    (.scale 325 (.square (.sub (.constant 1) (.square (dictionaryExpr D.sz)))))

def signalExpr : Expr :=
  .mul (.mul (.mul (.adj (dictionaryExpr D.z2)) (dictionaryExpr D.W)) (dictionaryExpr D.z2)) (dictionaryExpr D.W)

def baseExpr : Expr := .add (.add (.constant (-1)) signalExpr) (.adj signalExpr)

@[simp] theorem letterExpr_sound (l : Letter) : (letterExpr l).eval = letterPolynomial l := by
  simp only [letterExpr,letterPolynomial]; split <;> simp only [Expr.eval,dictionaryExpr_sound]

@[simp] theorem shortExpr_sound (w : ShortWord) : (shortExpr w).eval = shortPolynomial w := by
  cases w <;> simp only [shortExpr,shortPolynomial,Expr.eval,letterExpr_sound]

@[simp] theorem normExpr_sound (w : ShortWord) : (normExpr w).eval = norm14 w := by
  cases w <;> simp only [normExpr,norm14,Expr.eval,Expr.eval_square,letterExpr_sound]

@[simp] theorem majorantExpr_sound (LR : ShortWord × ShortWord) : (majorantExpr LR).eval = majorant14 LR := by
  simp only [majorantExpr,majorant14,Expr.eval_sub,Expr.eval,normExpr_sound,shortExpr_sound]

@[simp] theorem selectorExpr_sound : selectorExpr.eval = selectorPolynomial := by
  simp only [selectorExpr,selectorPolynomial,Expr.eval_sub,Expr.eval_square,Expr.eval]

/-- The explicit certificate expression evaluates to `q14`. -/
theorem q14Expr_sound : q14Expr.eval = q14 := by
  simp [q14Expr,q14,Expr.eval,Expr.eval_square,Expr.eval_sub,Expr.eval_sum,
    List.map_map,Function.comp_def,dictionaryExpr_sound,← MonoidAlgebra.one_def]

theorem signalExpr_sound : signalExpr.eval = quarticSignal := by
  simp only [signalExpr,quarticSignal,Expr.eval,dictionaryExpr_sound]

/-- The base expression evaluates to the signal polynomial and its adjoint, shifted by `-1`. -/
theorem baseExpr_sound : baseExpr.eval = -1+quarticSignal+star quarticSignal := by
  simp [baseExpr,Expr.eval,signalExpr_sound,← MonoidAlgebra.one_def]

end PolyCounterexample.Quartic.Certificate
