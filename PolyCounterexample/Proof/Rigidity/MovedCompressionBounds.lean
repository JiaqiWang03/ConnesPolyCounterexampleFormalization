module

public import PolyCounterexample.Proof.Rigidity.TemporaryCompressionFamily
public import PolyCounterexample.Proof.Rigidity.ThirdTargetTransport
public import PolyCounterexample.Proof.Rigidity.FixedRootActions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- The mixed commutator target indexed by a pair of root positions. -/
def rootTarget (x y : G) (Z : Fin 3 → G) (i j : Fin 3) : G :=
  (x*Z i*x⁻¹*(Z i)⁻¹)⁻¹*(y*Z j*y⁻¹*(Z j)⁻¹)*
    (x*Z i*x⁻¹*(Z i)⁻¹)*(y*Z j*y⁻¹*(Z j)⁻¹)⁻¹

/-- All six moved-root compressions have the original 331ε bound. -/
theorem moved_compression_bounds (r q a x z : G) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (hrx : L.commDist r x ≤ 2*ε)
    (hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε)
    (haz : L.commDist a z ≤ ε) (haz3 : L.commDist a (threeOrbit r z 2) ≤ ε)
    (hp : L.dist (a*threeOrbit r z 1*a⁻¹)
      ((x*z*x⁻¹*z⁻¹)⁻¹*((r*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(r*q))*(x*z*x⁻¹*z⁻¹)*
        ((r*q)*(x*z*x⁻¹*z⁻¹)⁻¹*(r*q))⁻¹) ≤ ε)
    (hUx : ∀ j, L.commDist (sixActions r q a j) x ≤ 18*ε)
    (hUy : ∀ j, L.commDist (sixActions r q a j) (q*x*q) ≤ 18*ε)
    (hKu : let U := sixActions r q a
      L.dist (((U 3)⁻¹*U 5)*U 2*((U 3)⁻¹*U 5)⁻¹) (U 4) ≤ 5*ε) :
    ∀ j : Fin 6, let ij := FullRelations.actionPair j
      L.dist (sixActions r q a j*threeOrbit r z ij.2*(sixActions r q a j)⁻¹)
        (rootTarget x (q*x*q) (threeOrbit r z) (min ij.1 ij.2) (max ij.1 ij.2)) ≤ 331*ε := by
  let U := sixActions r q a
  let Z := threeOrbit r z
  let p12 := a*Z 1*a⁻¹
  let P := threeOrbit r p12
  let d := x*z*x⁻¹*z⁻¹
  let et := (r*q)*d⁻¹*(r*q)
  let p := d⁻¹*et*d*et⁻¹
  have hqp : q*p⁻¹*q = r⁻¹*p*r := (temporary_target_reflections r q d hq hqr).2
  have htemp := temporary_compression_family L r q a z p hε hr hq hqr hqz hqp hp
  dsimp only at htemp
  have hf0 : threeOrbit r a 0*Z 1*(threeOrbit r a 0)⁻¹ = P 0 := rfl
  have hf1 := cyclic_compression_eq r a z p12 hr 0 1 0 hf0
  have hf2 := cyclic_compression_eq r a z p12 hr 1 2 1 hf1
  have hseed := temporary_target_seed L r q x z p12 hr hq hqr hqz hrx hdz hp
  dsimp only at hseed
  have hs0 : L.dist (P 0) (rootTarget x (q*x*q) Z 0 1) ≤ 11*ε := hseed.1
  have hs1 : L.dist (P 1) (rootTarget x (q*x*q) Z 1 2) ≤ 27*ε := hseed.2
  let K := (U 3)⁻¹*U 5
  have hKz2 : L.dist (K*Z 1*K⁻¹) (Z 2) ≤ 2*ε := by
    exact root_transport_of_compressions L (U 3) (U 5) (Z 1) (Z 2) (P 1) (htemp 5) hf1
  obtain ⟨hAz,hBz⟩ := fixed_root_actions L r q a z hr hq hqr hqz haz haz3
  have hfix3 : L.commDist (U 3) (Z 0) ≤ ε := hAz 1 0 (by decide)
  have hfix5 : L.commDist (U 5) (Z 0) ≤ ε := hBz 2 0 (by decide)
  have hKz1 : L.dist (K*Z 0*K⁻¹) (Z 0) ≤ 2*ε := by
    rw [L.conjugate_displacement]
    have he := L.commDist_mul_left (U 3)⁻¹ (U 5) (Z 0)
    rw [L.commDist_inv_left] at he
    change L.commDist K (Z 0) ≤ _ at he ⊢
    linarith
  have hKx : L.commDist K x ≤ 36*ε := by
    have he := L.commDist_mul_left (U 3)⁻¹ (U 5) x
    rw [L.commDist_inv_left] at he
    change L.commDist K x ≤ _ at he ⊢
    have h3 := hUx 3
    have h5 := hUx 5
    change L.commDist (U 3) x ≤ _ at h3
    change L.commDist (U 5) x ≤ _ at h5
    linarith
  have hKy : L.commDist K (q*x*q) ≤ 36*ε := by
    have he := L.commDist_mul_left (U 3)⁻¹ (U 5) (q*x*q)
    rw [L.commDist_inv_left] at he
    change L.commDist K (q*x*q) ≤ _ at he ⊢
    have h3 := hUy 3
    have h5 := hUy 5
    change L.commDist (U 3) (q*x*q) ≤ _ at h3
    change L.commDist (U 5) (q*x*q) ≤ _ at h5
    linarith
  have hs2 : L.dist (P 2) (rootTarget x (q*x*q) Z 0 2) ≤ 329*ε := by
    have he := third_target_transport L K x (q*x*q) (Z 0) (Z 1) (Z 2) (U 2) (U 4) p12
      hKx hKy hKz1 hKz2 hKu (htemp 2) hs0
    change L.dist (U 4*Z 0*(U 4)⁻¹) (rootTarget x (q*x*q) Z 0 2) ≤ _ at he
    change U 4*Z 0*(U 4)⁻¹ = P 2 at hf2
    rw [hf2] at he
    exact he
  intro j
  dsimp only
  have hcompare : L.dist (P (temporaryTargetIndex j))
      (rootTarget x (q*x*q) Z (min (FullRelations.actionPair j).1 (FullRelations.actionPair j).2)
        (max (FullRelations.actionPair j).1 (FullRelations.actionPair j).2)) ≤ 329*ε := by
    fin_cases j
    · exact hs0.trans (by linarith)
    · exact hs2
    · exact hs0.trans (by linarith)
    · exact hs1.trans (by linarith)
    · exact hs2
    · exact hs1.trans (by linarith)
  have ht := L.dist_triangle (U j*Z (FullRelations.actionPair j).2*(U j)⁻¹)
    (P (temporaryTargetIndex j))
    (rootTarget x (q*x*q) Z (min (FullRelations.actionPair j).1 (FullRelations.actionPair j).2)
      (max (FullRelations.actionPair j).1 (FullRelations.actionPair j).2))
  have hj := htemp j
  change L.dist (U j*Z (FullRelations.actionPair j).2*(U j)⁻¹) (P (temporaryTargetIndex j)) ≤ _ at hj
  change L.dist (U j*Z (FullRelations.actionPair j).2*(U j)⁻¹) _ ≤ _
  linarith

end PolyCounterexample.Rigidity
