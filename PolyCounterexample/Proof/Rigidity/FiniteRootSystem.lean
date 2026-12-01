module

public import PolyCounterexample.Proof.Rigidity.FiniteRelationsAssembly
public import PolyCounterexample.Proof.Rigidity.ReflectedRootBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate FiniteRelations
variable {G : Type*} [Group G]

/-- The finite generator tuple built from two base elements and a three-element root orbit. -/
def rootTuple (x y : G) (Z : Fin 3 → G) : Generator → G :=
  ![x,y,Z 0,Z 1,Z 2,x*y*x⁻¹*y⁻¹,
    x*Z 0*x⁻¹*(Z 0)⁻¹, x*Z 1*x⁻¹*(Z 1)⁻¹, x*Z 2*x⁻¹*(Z 2)⁻¹,
    y*Z 0*y⁻¹*(Z 0)⁻¹, y*Z 1*y⁻¹*(Z 1)⁻¹, y*Z 2*y⁻¹*(Z 2)⁻¹]

/-- The `x` entry of a root tuple is its first base element. -/
@[simp] theorem rootTuple_x (a b : G) (Z : Fin 3 → G) : rootTuple a b Z x = a := rfl
/-- The `y` entry of a root tuple is its second base element. -/
@[simp] theorem rootTuple_y (a b : G) (Z : Fin 3 → G) : rootTuple a b Z y = b := rfl
/-- The `c` entry is the commutator of the two base elements. -/
@[simp] theorem rootTuple_c (a b : G) (Z : Fin 3 → G) : rootTuple a b Z c = a*b*a⁻¹*b⁻¹ := rfl
/-- The root entries are the three supplied orbit elements. -/
@[simp] theorem rootTuple_z (a b : G) (Z : Fin 3 → G) (i : Fin 3) : rootTuple a b Z (z i) = Z i := by fin_cases i <;> rfl
/-- The `d` entries are commutators with the first base element. -/
@[simp] theorem rootTuple_d (a b : G) (Z : Fin 3 → G) (i : Fin 3) : rootTuple a b Z (d i) = a*Z i*a⁻¹*(Z i)⁻¹ := by fin_cases i <;> rfl
/-- The `e` entries are commutators with the second base element. -/
@[simp] theorem rootTuple_e (a b : G) (Z : Fin 3 → G) (i : Fin 3) : rootTuple a b Z (e i) = b*Z i*b⁻¹*(Z i)⁻¹ := by fin_cases i <;> rfl

/-- Every crossing equation holds exactly in a root tuple. -/
theorem rootTuple_crossing (a b : G) (Z : Fin 3 → G) (i : Fin 7) :
    rootTuple a b Z (crossingA i) * rootTuple a b Z (crossingB i) =
      rootTuple a b Z (crossingQ i) * rootTuple a b Z (crossingB i) * rootTuple a b Z (crossingA i) := by
  fin_cases i <;> simp [crossingA, crossingB, crossingQ, rootTuple, x, y, z] <;> group

/-- The intermediate root bounds imply all finite-relation defects with constant 140. -/
theorem finite_root_system (L : InvariantLength G) (r q x z : G) {ε : ℝ}
    (hε : 0 ≤ ε) (hr : r^3 = 1) (hq : q*q = 1) (hqr : q*r*q = r⁻¹) (hqz : q*z*q = z⁻¹)
    (hrx : L.commDist r x ≤ 2*ε)
    (hzz : L.commDist z (threeOrbit r z 1) ≤ ε)
    (hcx : L.commDist (x*(q*x*q)*x⁻¹*(q*x*q)⁻¹) x ≤ ε)
    (hdx : L.commDist (x*z*x⁻¹*z⁻¹) x ≤ ε)
    (hdz : L.commDist (x*z*x⁻¹*z⁻¹) z ≤ ε)
    (hdz1 : L.commDist (x*z*x⁻¹*z⁻¹) (threeOrbit r z 1) ≤ ε)
    (hxp : L.value (x^5) ≤ ε) (hzp : L.value (z^5) ≤ ε) :
    ∀ R ∈ FiniteRelations.equations,
      L.dist (ThomGame.Word.eval (rootTuple x (q*x*q) (threeOrbit r z)) R.left)
        (ThomGame.Word.eval (rootTuple x (q*x*q) (threeOrbit r z)) R.right) ≤ 140*ε := by
  let y := q*x*q
  let Z := threeOrbit r z
  let D := fun i : Fin 3 => x*Z i*x⁻¹*(Z i)⁻¹
  let E := fun i : Fin 3 => y*Z i*y⁻¹*(Z i)⁻¹
  let c := x*y*x⁻¹*y⁻¹
  obtain ⟨hDx,hDdiag,hDz⟩ := root_orbit_bounds L r x z hε hr hrx hzz hdx hdz hdz1
  obtain ⟨hEy,hEz,hEE⟩ := reflected_root_bounds L r q x z hε hq hqr hqz hDx hDdiag hDz
  have hDD (i j : Fin 3) : L.commDist (D i) (D j) ≤ 140*ε := by
    have he := L.commDist_group_commutator (D i) x (Z j)
    change L.commDist (D i) (D j) ≤ 2*L.commDist (D i) x + 2*L.commDist (D i) (Z j) at he
    have h1 := hDx i
    have h2 := hDz i j
    change L.commDist (D i) (D j) ≤ _
    linarith
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqy : q*y*q = x := by
    change q*(q*x*q)*q = x
    calc
      _ = (q*q)*x*(q*q) := by group
      _ = x := by rw [hq, one_mul, mul_one]
  have hqc : q*c*q⁻¹ = c⁻¹ := by
    change q*(x*y*x⁻¹*y⁻¹)*q⁻¹ = _
    rw [conjugate_group_commutator, hqi, hqy]
    change y*x*y⁻¹*x⁻¹ = c⁻¹
    dsimp [c]
    group
  have hcy : L.commDist c y ≤ ε := by
    have he := L.commDist_conjugate c x q
    rw [hqc, hqi, L.commDist_inv_left] at he
    exact he.trans_le hcx
  have hZpow (i : Fin 3) : L.value ((Z i)^5) ≤ 140*ε := by
    change L.value ((threeOrbit r z i)^5) ≤ _
    rw [← threeOrbit_pow, threeOrbit_value]
    exact hzp.trans (by linarith)
  have hyp : L.value (y^5) ≤ 140*ε := by
    have he := map_pow (MulAut.conj q) x 5
    change q*x^5*q⁻¹ = (q*x*q⁻¹)^5 at he
    have hn : L.value (y^5) = L.value (x^5) := by
      have he' : y^5 = q*x^5*q⁻¹ := by simpa only [hqi] using he.symm
      rw [he', L.conj]
    exact hn.trans_le (hxp.trans (by linarith))
  apply finite_relations_of_bounds L (rootTuple x y Z)
  · apply finite_commutation_families L
    · intro i j
      simpa only [rootTuple_z] using (threeOrbit_pair_commutation L hr z hε hzz i j).trans (by linarith)
    · intro i j; simpa only [rootTuple_d] using hDD i j
    · intro i j; simpa only [rootTuple_e] using hEE i j
    · simpa only [rootTuple_c, rootTuple_x] using hcx.trans (show ε ≤ 140*ε by linarith)
    · simpa only [rootTuple_c, rootTuple_y] using hcy.trans (show ε ≤ 140*ε by linarith)
    · intro i; simpa only [rootTuple_d, rootTuple_x] using (hDx i).trans (show 13*ε ≤ 140*ε by linarith)
    · intro i; simpa only [rootTuple_e, rootTuple_y] using (hEy i).trans (show 31*ε ≤ 140*ε by linarith)
    · intro i j; simpa only [rootTuple_d, rootTuple_z] using (hDz i j).trans (show 21*ε ≤ 140*ε by linarith)
    · intro i j; simpa only [rootTuple_e, rootTuple_z] using (hEz i j).trans (show 39*ε ≤ 140*ε by linarith)
  · intro i
    rw [rootTuple_crossing, L.dist_self]
    linarith
  · intro g hg
    simp only [basicEntries, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · simpa only [rootTuple_x] using hxp.trans (show ε ≤ 140*ε by linarith)
    · simpa only [rootTuple_y] using hyp
    · simpa only [rootTuple_z] using hZpow 0
    · simpa only [rootTuple_z] using hZpow 1
    · simpa only [rootTuple_z] using hZpow 2

end PolyCounterexample.Rigidity
