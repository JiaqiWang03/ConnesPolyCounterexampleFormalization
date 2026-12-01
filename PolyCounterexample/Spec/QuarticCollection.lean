module

public import PolyCounterexample.Proof.Certificates.QuarticExpression
public import PolyCounterexample.Proof.Certificates.QuarticCyclic

@[expose] public section
namespace PolyCounterexample.Quartic

namespace Certificate

local instance collectionWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

/-- All cyclic rotations of a word, including the original word. -/
def rotations (w : MultiWord 37) : List (MultiWord 37) :=
  (List.range (w.toList.length+1)).map (fun n => FreeMonoid.ofList (w.toList.rotate n))

/-- Choose the lexicographically least word among a designated head and a list. -/
def leastWord (w : MultiWord 37) (ws : List (MultiWord 37)) : MultiWord 37 :=
  ws.foldl (fun a b => if compare b.toList a.toList = .lt then b else a) w

/-- Halve both components of a Gaussian integer using integer division. -/
def halfGaussian (c : GaussianInt) : GaussianInt := ⟨c.re/2,c.im/2⟩

/-- The paper's representative rule, applied after collecting cyclic coefficients.
The half-coefficients are checked to be exact on the two fixed Hermitian inputs. -/
def collectClass (wc : MultiWord 37 × GaussianInt) : Raw :=
  let w := wc.1
  let c := wc.2
  let v := cyclicKey (star w)
  if w = v then
    match (rotations w).filter (fun u => u = star u) with
    | [] => [(w,halfGaussian c),(star w,halfGaussian c)]
    | u::us => [(leastWord u us,c)]
  else if compare w.toList v.toList = .lt then [(w,c)] else [(star v,c)]

/-- Collect cyclic coefficients and choose Hermitian representatives. -/
def hermitianCollect (p : Raw) : Raw := normalize ((cyclicRaw p).flatMap collectClass)

end Certificate

open Certificate

/-- Formula (A.7), using the linearity of the Hermitian collection rule on the
fixed constant and penalty parts so that its enormous scale stays symbolic. -/
noncomputable def collectedPolynomial (m : ℤ) : Polynomial37 :=
  denote (hermitianCollect baseExpr.raw) + m • denote (hermitianCollect q14Expr.raw)

/-- The collected representative at the original symbolic quartic scale. -/
noncomputable def fFour : Polynomial37 := collectedPolynomial quarticScale

end PolyCounterexample.Quartic
