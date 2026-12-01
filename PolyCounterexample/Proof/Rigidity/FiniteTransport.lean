module

public import PolyCounterexample.Spec.FiniteTransport
public import PolyCounterexample.Proof.Rigidity.CommutatorTransport
public import PolyCounterexample.Proof.Rigidity.ShortIntegerPaths
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Analysis Certificate

/-- The matrix form of the commutator transport estimate. -/
theorem commutator_transport_estimate : CommutatorTransportEstimate := by
  intro n _ a b c
  change commError b.val (a*c*a⁻¹*c⁻¹) ≤ 2 * commError c.val b +
    2 * commError a.val (a*b*a⁻¹*b⁻¹) + commError c.val (a*b*a⁻¹*b⁻¹)
  rw [commError_swap c b]
  exact commutator_transport a b c

/-- Recover all three integer braid relations from the nonbraid defects. -/
theorem integer_braid_recovery : IntegerBraidRecovery := by
  intro n _ U ε hε h i
  let L := matrixInvariantLength n
  fin_cases i
  · change unitaryDist (U 0 * (U 2)⁻¹ * U 0) ((U 2)⁻¹ * U 0 * (U 2)⁻¹) ≤ _
    rw [unitaryDist_eq_length]
    exact braid_of_seeds L (U 0) (U 2) (U 1) (U 3) (U 4) (U 5) hε (braid_seeds_0 L U ε h)
  · change unitaryDist (U 1 * (U 4)⁻¹ * U 1) ((U 4)⁻¹ * U 1 * (U 4)⁻¹) ≤ _
    rw [unitaryDist_eq_length]
    exact braid_of_seeds L (U 1) (U 4) (U 0) (U 5) (U 2) (U 3) hε (braid_seeds_1 L U ε h)
  · change unitaryDist (U 3 * (U 5)⁻¹ * U 3) ((U 5)⁻¹ * U 3 * (U 5)⁻¹) ≤ _
    rw [unitaryDist_eq_length]
    exact braid_of_seeds L (U 3) (U 5) (U 2) (U 4) (U 0) (U 1) hε (braid_seeds_2 L U ε h)

/-- The five-step integer transport bound in unitary distance form. -/
theorem integer_five_step_transport : IntegerFiveStepTransport := by
  intro n _ U ε _ h
  change unitaryDist (((U 3)⁻¹ * U 5) * U 2 * ((U 3)⁻¹ * U 5)⁻¹) (U 4) ≤ _
  rw [unitaryDist_eq_length]
  have he := five_step_transport (matrixInvariantLength n) U ε h
  simpa only [InvariantLength.dist, matrixInvariantLength, mul_inv_rev, inv_inv, mul_assoc] using he

end PolyCounterexample.Rigidity
