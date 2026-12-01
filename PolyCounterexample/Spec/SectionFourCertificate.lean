module

public import PolyCounterexample.Spec.IntegerRelations
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

/-- Certificate words in six free generators and their formal inverses. -/
abbrev CertificateWord := FreeGroup (Fin 6)

/-- The rational group ring in which the short certificate is expanded. -/
abbrev CertificateRing := MonoidAlgebra ℚ CertificateWord

/-- The ordered generators 12, 13, 21, 23, 31, 32 used for grouping the residual. -/
def certificateImage : CertificateWord →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  FreeGroup.lift ![
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) 1,
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 2) 1,
    Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 3) ≠ 0) 1,
    Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 3) ≠ 2) 1,
    Matrix.SpecialLinearGroup.transvection (by decide : (2 : Fin 3) ≠ 0) 1,
    Matrix.SpecialLinearGroup.transvection (by decide : (2 : Fin 3) ≠ 1) 1]

/-- The symmetric free-group Laplacian used in the integer certificate. -/
def certificateDelta : CertificateRing :=
  12 - ∑ i : Fin 6, (MonoidAlgebra.single (FreeGroup.of i) 1 +
                       MonoidAlgebra.single (FreeGroup.of i)⁻¹ 1)

/-- The Hermitian square of an integer word sum, expanded directly in the rational group ring. -/
def certificateSquare (q : CertificateWord →₀ ℤ) : CertificateRing :=
  ∑ u ∈ q.support, ∑ v ∈ q.support,
    MonoidAlgebra.single (u⁻¹ * v) ((q u : ℚ) * (q v : ℚ))

/-- Subtract the weighted Hermitian squares from the target spectral polynomial. -/
def certificateResidual (a : Fin 3263 → ℚ) (q : Fin 3263 → CertificateWord →₀ ℤ) :
    CertificateRing :=
  ((1 / 24^2 : ℚ) • (certificateDelta^2 - (1 / 6 : ℚ) • certificateDelta)) -
    ∑ i, a i • certificateSquare (q i)

/-- A possibly inverted integer relator together with its conjugating word. -/
structure RelatorFactor where
  conjugator : CertificateWord
  relator : Fin 15
  inverted : Bool

/-- Expand a relator factor as a conjugate in the free group. -/
def RelatorFactor.word (s : RelatorFactor) : CertificateWord :=
  let r := FreeGroup.mk (IntegerRelations.relator s.relator)
  s.conjugator * (if s.inverted then r⁻¹ else r) * s.conjugator⁻¹

/-- The exact coefficient-mass budget of the short certificate. -/
def shortCertificateBudget : ℚ := 238056328850089 / 288000000000000

/-- The short-certificate coefficient-mass budget is strictly below one. -/
theorem shortCertificateBudget_lt_one : shortCertificateBudget < 1 := by
  norm_num [shortCertificateBudget]

/-- `lem:Kshort`. The representative depends only on the image in SL₃(ℤ) and belongs
to the support; the budget therefore excludes exactly one word per nonempty class. -/
def ShortIntegerCertificate : Prop :=
  ∃ (a : Fin 3263 → ℚ) (q : Fin 3263 → CertificateWord →₀ ℤ), (∀ i, 0 < a i) ∧
    let z := (certificateResidual a q).coeff
    ∃ rep : Matrix.SpecialLinearGroup (Fin 3) ℤ → CertificateWord,
      (∀ u ∈ z.support,
        let g := certificateImage u
        rep g ∈ z.support ∧ certificateImage (rep g) = g ∧
        (∑ v ∈ z.support.filter (fun v ↦ certificateImage v = g), z v) = 0 ∧
        ∃ l : List RelatorFactor, l.length ≤ 13 ∧ (l.map RelatorFactor.word).prod =
          (rep g)⁻¹ * u) ∧
      (∑ u ∈ z.support.filter (fun u ↦ u ≠ rep (certificateImage u)), |z u|) =
        shortCertificateBudget

end PolyCounterexample.Blueprint
