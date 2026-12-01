module

public import PolyCounterexample.Proof.Rigidity.TemporaryCompression
public import PolyCounterexample.Proof.Rigidity.OrbitControl
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- The six plain and reflected cyclic conjugation actions. -/
def sixActions (r q a : G) : Fin 6 → G :=
  ![a, q*a*q, r*(q*a*q)*r⁻¹, r*a*r⁻¹, r⁻¹*a*r, r⁻¹*(q*a*q)*r]

/-- The temporary target selected by each of the six actions. -/
def temporaryTargetIndex : Fin 6 → Fin 3 := ![0,2,0,1,2,1]

/-- An exact compression identity transports to the next cyclic indices. -/
theorem cyclic_compression_eq (r a z p : G) (hr : r^3 = 1)
    (i j k : Fin 3)
    (h : threeOrbit r a i*threeOrbit r z j*(threeOrbit r a i)⁻¹ = threeOrbit r p k) :
    threeOrbit r a (i+1)*threeOrbit r z (j+1)*(threeOrbit r a (i+1))⁻¹ =
      threeOrbit r p (k+1) := by
  have he := congrArg (fun w => r*w*r⁻¹) h
  have hi : r*(threeOrbit r a i*threeOrbit r z j*(threeOrbit r a i)⁻¹)*r⁻¹ =
      (r*threeOrbit r a i*r⁻¹)*(r*threeOrbit r z j*r⁻¹)*(r*threeOrbit r a i*r⁻¹)⁻¹ := by group
  rw [hi, threeOrbit_cycle hr, threeOrbit_cycle hr, threeOrbit_cycle hr] at he
  exact he

/-- A compression estimate transports to the next cyclic indices without loss. -/
theorem cyclic_compression_bound (r a z p : G) (hr : r^3 = 1)
    (i j k : Fin 3) {ε : ℝ}
    (h : L.dist (threeOrbit r a i*threeOrbit r z j*(threeOrbit r a i)⁻¹)
      (threeOrbit r p k) ≤ ε) :
    L.dist (threeOrbit r a (i+1)*threeOrbit r z (j+1)*(threeOrbit r a (i+1))⁻¹)
      (threeOrbit r p (k+1)) ≤ ε := by
  have he := L.dist_conjugate r
    (threeOrbit r a i*threeOrbit r z j*(threeOrbit r a i)⁻¹) (threeOrbit r p k)
  have hi : r*(threeOrbit r a i*threeOrbit r z j*(threeOrbit r a i)⁻¹)*r⁻¹ =
      (r*threeOrbit r a i*r⁻¹)*(r*threeOrbit r z j*r⁻¹)*(r*threeOrbit r a i*r⁻¹)⁻¹ := by group
  rw [hi, threeOrbit_cycle hr, threeOrbit_cycle hr, threeOrbit_cycle hr] at he
  exact he.trans_le h

/-- The three forward and three reverse compressions to temporary targets. -/
theorem temporary_compression_family (r q a z p : G) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (hqp : q*p⁻¹*q = r⁻¹*p*r)
    (hp : L.dist (a*threeOrbit r z 1*a⁻¹) p ≤ ε) :
    let p12 := a*threeOrbit r z 1*a⁻¹
    ∀ j : Fin 6, L.dist (sixActions r q a j*threeOrbit r z (FullRelations.actionPair j).2*
      (sixActions r q a j)⁻¹) (threeOrbit r p12 (temporaryTargetIndex j)) ≤ 2*ε := by
  dsimp only
  let p12 := a*threeOrbit r z 1*a⁻¹
  have hf0 : L.dist (threeOrbit r a 0*threeOrbit r z 1*(threeOrbit r a 0)⁻¹)
      (threeOrbit r p12 0) ≤ 2*ε := by
    change L.dist p12 p12 ≤ _
    rw [L.dist_self]
    linarith
  have hf1 := cyclic_compression_bound L r a z p12 hr 0 1 0 hf0
  have hf2 := cyclic_compression_bound L r a z p12 hr 1 2 1 hf1
  have hqz2 : q*threeOrbit r z 1*q = (threeOrbit r z 2)⁻¹ := by
    rw [threeOrbit_reflection hq hqr, hqz, threeOrbit_inverse]
    rfl
  have hb0 : L.dist (threeOrbit r (q*a*q) 0*threeOrbit r z 2*(threeOrbit r (q*a*q) 0)⁻¹)
      (threeOrbit r p12 2) ≤ 2*ε :=
    reverse_temporary_compression L r q a (threeOrbit r z 1) (threeOrbit r z 2) p hq hqz2 hqp hp
  have hb1 := cyclic_compression_bound L r (q*a*q) z p12 hr 0 2 2 hb0
  have hb2 := cyclic_compression_bound L r (q*a*q) z p12 hr 1 0 0 hb1
  intro j
  fin_cases j
  · exact hf0
  · exact hb0
  · exact hb1
  · exact hf1
  · exact hf2
  · exact hb2

end PolyCounterexample.Rigidity
