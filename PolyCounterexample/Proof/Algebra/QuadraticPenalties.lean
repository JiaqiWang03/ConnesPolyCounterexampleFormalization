module

public import PolyCounterexample.Proof.Algebra.ComplexStar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The zero polynomial belongs to the contraction quadratic module. -/
theorem quadratic_zero : (0 : ComplexPolynomial) ∈ contractionQuadraticModule :=
  ⟨[],[],by simp⟩

/-- Hermitian squares belong to the contraction quadratic module. -/
theorem quadratic_square (a : ComplexPolynomial) : hermitianSquare a ∈ contractionQuadraticModule :=
  ⟨[a],[],by simp⟩

/-- Localizing squares belong to the contraction quadratic module. -/
theorem quadratic_localizing (j : Fin 6) (b : ComplexPolynomial) :
    localizingSquare (j,b) ∈ contractionQuadraticModule := ⟨[],[(j,b)],by simp⟩

/-- The contraction quadratic module is closed under addition. -/
theorem quadratic_add {p q : ComplexPolynomial} (hp : p ∈ contractionQuadraticModule)
    (hq : q ∈ contractionQuadraticModule) : p+q ∈ contractionQuadraticModule := by
  obtain ⟨as,bs,rfl⟩ := hp
  obtain ⟨cs,ds,rfl⟩ := hq
  refine ⟨as++cs,bs++ds,?_⟩
  simp only [List.map_append,List.sum_append]
  abel

/-- Suffix localizers in the telescoping identity of Remark 5.11. -/
def wordLocalizers : List (Fin 6) → List (Fin 6 × ComplexPolynomial)
  | [] => []
  | j::w => (j,complexWord w)::wordLocalizers w

/-- Each word localizer satisfies the stated algebraic identity. -/
theorem word_localizing_identity (w : Word) :
    1-adjoint (complexWord w)*complexWord w = ((wordLocalizers w).map localizingSquare).sum := by
  induction w using List.rec with
  | nil =>
    change 1-adjoint (complexWord 1)*complexWord 1 = 0
    simp
  | cons j w ih =>
    have hw : complexWord (j::w) = complexVariable j*complexWord w :=
      complexWord.map_mul (FreeMonoid.of j) w
    simp only [wordLocalizers,List.map_cons,List.sum_cons,← ih,hw,complex_adjoint_mul,
      complex_adjoint_variable,localizingSquare]
    noncomm_ring

/-- The quadratic defect attached to a word has the expected expansion. -/
theorem quadratic_word_defect (w : Word) : 1-adjoint (complexWord w)*complexWord w ∈ contractionQuadraticModule :=
  ⟨[],wordLocalizers w,by simpa only [List.map_nil,List.sum_nil,zero_add] using word_localizing_identity w⟩

/-- Every word penalty, hence each literal penalty in f, belongs to M₆. -/
theorem quadratic_word_penalty (w : Word) :
    2-complexWord w-adjoint (complexWord w) ∈ contractionQuadraticModule := by
  have h := quadratic_add (quadratic_square (1-complexWord w)) (quadratic_word_defect w)
  convert h using 1
  simp only [hermitianSquare,complex_adjoint_sub,complex_adjoint_one]
  noncomm_ring <;> simp [smul_eq_mul] <;> abel

end PolyCounterexample
