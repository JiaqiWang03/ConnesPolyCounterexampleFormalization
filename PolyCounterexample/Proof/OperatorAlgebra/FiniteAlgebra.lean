module

public import PolyCounterexample.Proof.OperatorAlgebra.SignOperator
public import PolyCounterexample.Proof.Algebra.TracialNorm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.OperatorRounding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra is closed in the operator-norm topology via its bicommutant description. -/
instance vonNeumann_closed (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- The underlying star subalgebra of a von Neumann algebra is closed. -/
instance vonNeumann_subalgebra_closed (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_closed M

/-- We use the intrinsic C-star order on the concrete algebra's subtype. -/
instance finiteAlgebraOrder (M : VonNeumannAlgebra H) : PartialOrder M.toStarSubalgebra :=
  CStarAlgebra.spectralOrder _

/-- The intrinsic C-star order is compatible with the involution. -/
instance finiteAlgebraStarOrder (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra :=
  CStarAlgebra.spectralOrderedRing _

/-- The operator sign viewed inside the von Neumann algebra containing a selfadjoint element. -/
def algebraSign (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra)
    (hA : IsSelfAdjoint A) : M.toStarSubalgebra :=
  ⟨operatorSign A, operatorSign_mem M A A.property (congrArg Subtype.val hA.star_eq)⟩

/-- The intrinsic operator sign is selfadjoint. -/
theorem algebraSign_star (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra) (hA : IsSelfAdjoint A) :
    star (algebraSign M A hA) = algebraSign M A hA := by
  apply Subtype.ext
  exact operatorSign_star (A : H →L[ℂ] H)

/-- The intrinsic operator sign squares to the identity. -/
theorem algebraSign_sq (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra) (hA : IsSelfAdjoint A) :
    algebraSign M A hA*algebraSign M A hA = 1 := by
  apply Subtype.ext
  exact operatorSign_sq (A : H →L[ℂ] H)

/-- Absolute value in the subtype coerces to absolute value in the ambient operator algebra. -/
theorem subtype_abs (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra) (hA : IsSelfAdjoint A) :
    ((CFC.abs A : M.toStarSubalgebra) : H →L[ℂ] H) = CFC.abs (A : H →L[ℂ] H) := by
  rw [CFC.abs_eq_cfc_norm A hA,CFC.abs_eq_cfc_norm _ (congrArg Subtype.val hA.star_eq)]
  exact M.toStarSubalgebra.subtype.map_cfc (fun t : ℝ => ‖t‖) A

/-- The intrinsic sign multiplied by a selfadjoint element gives its intrinsic absolute value. -/
theorem algebraSign_mul (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra) (hA : IsSelfAdjoint A) :
    algebraSign M A hA*A = CFC.abs A := by
  apply Subtype.ext
  change operatorSign (A : H →L[ℂ] H)*A = ((CFC.abs A : M.toStarSubalgebra) : H →L[ℂ] H)
  rw [subtype_abs M A hA]
  exact operatorSign_mul (A : H →L[ℂ] H) (congrArg Subtype.val hA.star_eq)

end PolyCounterexample.OperatorRounding
