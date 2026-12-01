module

public import PolyCounterexample.Spec.QuarticCyclic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem cyclic_of_eq {p q : Polynomial37} (h : p = q) : CyclicEquivalent p q := by
  subst q
  change p-p ∈ cyclicSpan
  simp

theorem cyclic_mul_comm (p q : Polynomial37) : CyclicEquivalent (p*q) (q*p) := by
  exact Submodule.subset_span ⟨p,q,rfl⟩

theorem cyclic_add {p p' q q' : Polynomial37} (hp : CyclicEquivalent p p')
    (hq : CyclicEquivalent q q') : CyclicEquivalent (p+q) (p'+q') := by
  change p+q-(p'+q') ∈ cyclicSpan
  rw [show p+q-(p'+q') = (p-p')+(q-q') by abel]
  exact cyclicSpan.add_mem hp hq

theorem cyclic_zsmul (m : ℤ) {p q : Polynomial37} (h : CyclicEquivalent p q) :
    CyclicEquivalent (m • p) (m • q) := by
  change m • p-m • q ∈ cyclicSpan
  rw [← smul_sub]
  exact cyclicSpan.toAddSubgroup.zsmul_mem h m

theorem cyclic_sum {ι : Type*} (xs : List ι) (f g : ι → Polynomial37)
    (h : ∀ x ∈ xs, CyclicEquivalent (f x) (g x)) :
    CyclicEquivalent (xs.map f).sum (xs.map g).sum := by
  induction xs with
  | nil => exact cyclic_of_eq rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact cyclic_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- The balance square attached to a dictionary word of length at most two. -/
def balanceSquare : ShortWord → Polynomial37
  | .one _ => 0
  | .two a b => (7 : ℤ) • (star (letterPolynomial a)*letterPolynomial a-
      letterPolynomial b*star (letterPolynomial b))^2

/-- Fourteen times the Hermitian residual square attached to one quadratic equation. -/
def residualSquare (LR : ShortWord × ShortWord) : Polynomial37 :=
  (14 : ℤ) • (star (shortPolynomial LR.1-shortPolynomial LR.2)*
    (shortPolynomial LR.1-shortPolynomial LR.2))

def diagonalSquare (w : ShortWord) : Polynomial37 :=
  (14 : ℤ) • (star (shortPolynomial w)*shortPolynomial w)

private theorem two_letter_norm_cyclic (A B : Polynomial37) :
    CyclicEquivalent ((7 : ℤ) • ((star A*A)^2+(star B*B)^2))
      ((14 : ℤ) • (star (A*B)*(A*B))+(7 : ℤ) • (star A*A-B*star B)^2) := by
  have hgram : CyclicEquivalent (star (A*B)*(A*B)) ((star A*A)*(B*star B)) := by
    simpa only [star_mul,mul_assoc] using cyclic_mul_comm (star B) (star A*A*B)
  have hsquare : CyclicEquivalent ((star B*B)^2) ((B*star B)^2) := by
    simpa only [pow_two,mul_assoc] using cyclic_mul_comm (star B) (B*star B*B)
  have hcomm := cyclic_mul_comm (B*star B) (star A*A)
  let M : Polynomial37 := star A*A
  let N : Polynomial37 := B*star B
  let P : Polynomial37 := star (A*B)*(A*B)
  let Q : Polynomial37 := (star B*B)^2
  let R : Polynomial37 := (B*star B)^2
  let S : Polynomial37 := N*M
  change P-M*N ∈ cyclicSpan at hgram
  change Q-R ∈ cyclicSpan at hsquare
  change S-M*N ∈ cyclicSpan at hcomm
  change (7 : ℤ) • (M^2+Q)-((14 : ℤ) • P+(7 : ℤ) • (M-N)^2) ∈ cyclicSpan
  rw [show (7 : ℤ) • (M^2+Q)-((14 : ℤ) • P+(7 : ℤ) • (M-N)^2) =
    (-14 : ℤ) • (P-M*N)+(7 : ℤ) • (Q-R)+(7 : ℤ) • (S-M*N) by
      simp only [M,N,P,Q,R,S,pow_two,star_mul,mul_sub,sub_mul,smul_add,smul_sub,mul_assoc]
      module]
  exact cyclicSpan.add_mem
    (cyclicSpan.add_mem (cyclicSpan.toAddSubgroup.zsmul_mem hgram (-14))
      (cyclicSpan.toAddSubgroup.zsmul_mem hsquare 7))
    (cyclicSpan.toAddSubgroup.zsmul_mem hcomm 7)

/-- The norm majorant of a short word is its residual diagonal plus its balance square. -/
theorem norm14_cyclic (w : ShortWord) :
    CyclicEquivalent (norm14 w) (diagonalSquare w+balanceSquare w) := by
  cases w with
  | one a => exact cyclic_of_eq (by simp [norm14,diagonalSquare,balanceSquare,shortPolynomial])
  | two a b => exact two_letter_norm_cyclic _ _

/-- Each majorant splits modulo commutators into residual and balance squares. -/
theorem majorant14_cyclic (LR : ShortWord × ShortWord) :
    CyclicEquivalent (majorant14 LR)
      (residualSquare LR+balanceSquare LR.1+balanceSquare LR.2) := by
  have hL := norm14_cyclic LR.1
  have hR := norm14_cyclic LR.2
  change _ ∈ cyclicSpan at hL hR ⊢
  rw [show majorant14 LR-(residualSquare LR+balanceSquare LR.1+balanceSquare LR.2) =
    (norm14 LR.1-(diagonalSquare LR.1+balanceSquare LR.1))+
      (norm14 LR.2-(diagonalSquare LR.2+balanceSquare LR.2)) by
    simp only [majorant14,residualSquare,diagonalSquare,star_sub,mul_sub,sub_mul,smul_sub,smul_add]
    module]
  exact cyclicSpan.add_mem hL hR

/-- The residual, selector, unitarity and balance-square representative of `q14`. -/
def q14Squares : Polynomial37 :=
  (quadraticEquations.map (fun LR =>
    residualSquare LR+balanceSquare LR.1+balanceSquare LR.2)).sum+
  (26 : ℤ) • selectorPolynomial^2+
  (7 : ℤ) • (penalizedSymbols.map (fun u => (1-star (dictionary u)*dictionary u)^2)).sum+
  (325 : ℤ) • (1-dictionary D.sz^2)^2

/-- Lemma A.3 at the polynomial level: the majorants are cyclically equivalent to exact squares. -/
theorem q14_cyclic_decomposition : CyclicEquivalent q14 q14Squares := by
  have h := cyclic_sum quadraticEquations majorant14
    (fun LR => residualSquare LR+balanceSquare LR.1+balanceSquare LR.2)
    (fun LR _ => majorant14_cyclic LR)
  change _ ∈ cyclicSpan at h ⊢
  rw [show q14-q14Squares =
    (quadraticEquations.map majorant14).sum-
      (quadraticEquations.map (fun LR =>
        residualSquare LR+balanceSquare LR.1+balanceSquare LR.2)).sum by
    unfold q14 q14Squares
    abel]
  exact h

/-- The signal polynomial together with the scaled square decomposition of its penalty. -/
def flatSquares (m : ℤ) : Polynomial37 := -1+quarticSignal+star quarticSignal+m • q14Squares

/-- The flat quartic is cyclically equivalent to its explicit square decomposition at every scale. -/
theorem flatPolynomial_cyclic_squares (m : ℤ) : CyclicEquivalent (flatPolynomial m) (flatSquares m) := by
  have h := cyclic_zsmul m q14_cyclic_decomposition
  change _ ∈ cyclicSpan at h ⊢
  rw [show flatPolynomial m-flatSquares m = m • q14-m • q14Squares by
    unfold flatPolynomial flatSquares
    abel]
  exact h

/-- Lemma A.3 for the actual scaled flat quartic `fFlat`. -/
theorem fFlat_cyclic_squares : CyclicEquivalent fFlat (flatSquares quarticScale) :=
  flatPolynomial_cyclic_squares _

end PolyCounterexample.Quartic
