module

public import PolyCounterexample.Proof.Quartic.CoreDictionary
public import PolyCounterexample.Proof.Quartic.RoundedFifth
public import PolyCounterexample.Proof.Rigidity.RetainedFullRecovery
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]
set_option maxHeartbeats 1600000

theorem unitary_commutator_length (A B : UnitaryMatrix d) :
    unitaryLength (unitaryGroupCommutator A B) = unitaryDist (A*B) (B*A) := by
  rw [unitaryDist_eq_length,mul_inv_rev]
  congr 1
  simp only [unitaryGroupCommutator,mul_assoc]

theorem perturbed_binomial (A B A' B' : UnitaryMatrix d) :
    unitaryDist A' B' ≤ unitaryDist A B+unitaryDist A A'+unitaryDist B B' := by
  have h1 := unitaryDist_triangle A' A B'
  have h2 := unitaryDist_triangle A B B'
  rw [unitaryDist_comm A' A] at h1
  linarith

theorem perturbed_commutation (A B A' B' : UnitaryMatrix d) {e α β : ℝ}
    (h : unitaryDist (A*B) (B*A) ≤ e)
    (hA : unitaryDist A A' ≤ α) (hB : unitaryDist B B' ≤ β) :
    unitaryLength (unitaryGroupCommutator A' B') ≤ e+2*α+2*β := by
  rw [unitary_commutator_length]
  have h1 := perturbed_binomial (A*B) (B*A) (A'*B') (B'*A')
  have h2 := unitaryDist_mul_pair A B A' B'
  have h3 := unitaryDist_mul_pair B A B' A'
  linarith

/-- Every non-fifth-power retained test has the paper's 213e bound. -/
theorem core_retained_nonpower (U : Symbol → UnitaryMatrix d) (t z s : UnitaryMatrix d)
    {e : ℝ} (he : 0 ≤ e)
    (hres : ∀ LR ∈ quadraticEquations,
      hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
        dictionaryShort (fun u => (U u).val) LR.2) ≤ e)
    (ht : unitaryDist (U D.t) t ≤ 11*e) (hz : unitaryDist (U D.z) z ≤ e)
    (ht6 : t^6 = 1) (hs3 : (U D.q*s)^3 = 1) (hc : CoreComparison U t z s e) :
    ∀ i : Fin 15, i.val ≠ 7 → unitaryLength (UnitaryReadout.retained s (U D.a) t z (U D.q) i) ≤ 213*e := by
  have hrel (L R : ShortWord) (hLR : (L,R) ∈ quadraticEquations) :
      unitaryDist (unitaryShort U L) (unitaryShort U R) ≤ e := by
    rw [unitaryShort_dist]
    exact hres (L,R) hLR
  have hcomm (u v : Symbol) (A B : UnitaryMatrix d) (α β : ℝ)
      (hLR : (.two (plain u) (plain v),.two (plain v) (plain u)) ∈ quadraticEquations)
      (hA : unitaryDist (U u) A ≤ α*e) (hB : unitaryDist (U v) B ≤ β*e)
      (hab : 1+2*α+2*β ≤ 213) : unitaryLength (unitaryGroupCommutator A B) ≤ 213*e := by
    have h := perturbed_commutation (U u) (U v) A B
      (hrel (.two (plain u) (plain v)) (.two (plain v) (plain u)) hLR) hA hB
    have hb := mul_le_mul_of_nonneg_right hab he
    nlinarith
  have hstein : unitaryLength ((U D.a*UnitaryReadout.aPlus (U D.a) t)*
      (UnitaryReadout.b (U D.a) (U D.q)*UnitaryReadout.aPlus (U D.a) t*U D.a)⁻¹) ≤ 213*e := by
    rw [← unitaryDist_eq_length]
    have h1 := hrel (.one (plain D.Ca)) (.two (plain D.b) (plain D.aPlus)) (by decide)
    have h2 := hrel (.two (plain D.a) (plain D.aPlus)) (.two (plain D.Ca) (plain D.a)) (by decide)
    change unitaryDist (U D.Ca) (U D.b*U D.aPlus) ≤ e at h1
    change unitaryDist (U D.a*U D.aPlus) (U D.Ca*U D.a) ≤ e at h2
    have h3 := unitaryDist_triangle (U D.a*U D.aPlus) (U D.Ca*U D.a) (U D.b*U D.aPlus*U D.a)
    rw [unitaryDist_mul_right] at h3
    have h4 := perturbed_binomial (U D.a*U D.aPlus) (U D.b*U D.aPlus*U D.a)
      (U D.a*UnitaryReadout.aPlus (U D.a) t)
      (UnitaryReadout.b (U D.a) (U D.q)*UnitaryReadout.aPlus (U D.a) t*U D.a)
    rw [unitaryDist_mul_left,unitaryDist_mul_right] at h4
    have h5 := unitaryDist_mul_pair (U D.b) (U D.aPlus)
      (UnitaryReadout.b (U D.a) (U D.q)) (UnitaryReadout.aPlus (U D.a) t)
    linarith [hc.b,hc.aPlus]
  have hcompression : unitaryLength ((U D.a*UnitaryReadout.z2 t z*(U D.a)⁻¹)*
      (UnitaryReadout.p (s*z*s) t z (U D.q))⁻¹) ≤ 213*e := by
    rw [← unitaryDist_eq_length]
    have h1 := hrel (.two (plain D.a) (plain D.z2)) (.two (plain D.p) (plain D.a)) (by decide)
    change unitaryDist (U D.a*U D.z2) (U D.p*U D.a) ≤ e at h1
    rw [unitaryDist_comm,← unitaryDist_right_solve,unitaryDist_comm] at h1
    have h2 := perturbed_binomial (U D.a*U D.z2*(U D.a)⁻¹) (U D.p)
      (U D.a*UnitaryReadout.z2 t z*(U D.a)⁻¹) (UnitaryReadout.p (s*z*s) t z (U D.q))
    rw [unitaryDist_mul_right,unitaryDist_mul_left] at h2
    linarith [hc.z2,hc.p]
  intro i hi
  fin_cases i
  · change unitaryLength (t^6) ≤ _
    rw [ht6,unitaryLength_one]
    positivity
  · change unitaryLength ((U D.q*s)^3) ≤ _
    rw [hs3,unitaryLength_one]
    positivity
  · exact hcomm D.t D.x t (s*z*s) 11 6 (by decide) ht hc.x (by norm_num)
  · exact hcomm D.a D.x (U D.a) (s*z*s) 0 6 (by decide) (by simp) hc.x (by norm_num)
  · exact hcomm D.z D.z2 z (UnitaryReadout.z2 t z) 1 48 (by decide) (by simpa using hz) hc.z2 (by norm_num)
  · exact hcomm D.d D.x (UnitaryReadout.d (s*z*s) z) (s*z*s) 16 6 (by decide) hc.d hc.x (by norm_num)
  · exact hcomm D.d D.z2 (UnitaryReadout.d (s*z*s) z) (UnitaryReadout.z2 t z) 16 48 (by decide) hc.d hc.z2 (by norm_num)
  · exact (hi rfl).elim
  · exact hcomm D.a D.b (U D.a) (UnitaryReadout.b (U D.a) (U D.q)) 0 1 (by decide) (by simp) (by simpa using hc.b) (by norm_num)
  · exact hcomm D.b D.aPlus (UnitaryReadout.b (U D.a) (U D.q)) (UnitaryReadout.aPlus (U D.a) t)
      1 47 (by decide) (by simpa using hc.b) hc.aPlus (by norm_num)
  · exact hstein
  · exact hcomm D.a D.z (U D.a) z 0 1 (by decide) (by simp) (by simpa using hz) (by norm_num)
  · exact hcomm D.a D.z3 (U D.a) (UnitaryReadout.z3 t z) 0 48 (by decide) (by simp) hc.z3 (by norm_num)
  · exact hcompression
  · exact hcomm D.v D.z (UnitaryReadout.v t) z 35 1 (by decide) hc.v (by simpa using hz) (by norm_num)

theorem sqrt_le_fourth_root {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Real.sqrt ρ ≤ Real.sqrt (Real.sqrt ρ) := by
  have h1 := Real.sqrt_le_one.mpr hρ1
  have h2 := Real.sq_sqrt (Real.sqrt_nonneg ρ)
  have h3 := Real.sqrt_nonneg ρ
  have h4 := Real.sqrt_nonneg (Real.sqrt ρ)
  nlinarith

/-- The actual independent rounding and core edits recover all fifteen
retained tests, with no omitted relation assumption. -/
theorem core_retained_bounds (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (U : Symbol → UnitaryMatrix d)
    (hself : ∀ u, 15 ≤ u.val → star (U u).val = (U u).val)
    (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs))
    (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val)^2 ≤ 5*Real.sqrt (quarticRho xs))
    (hρ1 : quarticRho xs ≤ 1) :
    ∃ t z s : UnitaryMatrix d,
      t^6 = 1 ∧ U D.q*t*U D.q = t⁻¹ ∧ U D.q*z*U D.q = z⁻¹ ∧
      s*s = 1 ∧ (U D.q*s)^3 = 1 ∧ CoreComparison U t z s (128*Real.sqrt (quarticRho xs)) ∧
      (∀ i : Fin 15, unitaryLength (UnitaryReadout.retained s (U D.a) t z (U D.q) i) ≤
        (2:ℝ)^15*Real.sqrt (Real.sqrt (quarticRho xs))) := by
  let e := 128*Real.sqrt (quarticRho xs)
  have he : 0 ≤ e := by positivity
  have hres : ∀ LR ∈ quadraticEquations,
      hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
        dictionaryShort (fun u => (U u).val) LR.2) ≤ e := by
    intro LR hLR
    have h := rounded_residual_bound xs hxs U h2 h4 LR hLR
    dsimp only [e]
    nlinarith [Real.sqrt_nonneg (quarticRho xs)]
  obtain ⟨t,z,s,ht6,htq,hzq,hss,hs3,ht,hz,hs⟩ := core_seed_of_quadratic_equations U hself hres
  have hc := core_dictionary_comparison U t z s hself hres ht hz hs
  have hnon := core_retained_nonpower U t z s he hres ht hz ht6 hs3 hc
  have hfifth := rounded_fifth_bound xs hxs U hself h2 h4 hρ1
  have hfifthU : unitaryLength ((U D.z)^5) ≤ 256*Real.sqrt (Real.sqrt (quarticRho xs)) := by
    simpa only [unitaryLength,unitaryDist,SubmonoidClass.coe_pow,Matrix.UnitaryGroup.one_val] using hfifth
  have hpow := unitaryDist_pow_bound z (U D.z) 5
  rw [unitaryDist_comm z (U D.z)] at hpow
  have htri := unitaryDist_triangle (z^5) ((U D.z)^5) 1
  change unitaryLength (z^5) ≤ unitaryDist (z^5) ((U D.z)^5)+unitaryLength ((U D.z)^5) at htri
  have hsqrt := sqrt_le_fourth_root (quarticRho_nonnegative xs hxs) hρ1
  have hzn : unitaryLength (z^5) ≤ (2:ℝ)^10*Real.sqrt (Real.sqrt (quarticRho xs)) := by
    dsimp only [e] at hz
    norm_num at hpow ⊢
    nlinarith only [hfifthU,htri,hpow,hz,hsqrt,Real.sqrt_nonneg (Real.sqrt (quarticRho xs))]
  refine ⟨t,z,s,ht6,htq,hzq,hss,hs3,hc,?_⟩
  intro i
  by_cases hi : i.val = 7
  · have hie : i = (7 : Fin 15) := Fin.ext hi
    subst i
    change unitaryLength (z^5) ≤ _
    exact hzn.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  · have h := hnon i hi
    dsimp only [e] at h
    norm_num at h ⊢
    nlinarith [Real.sqrt_nonneg (Real.sqrt (quarticRho xs))]

end PolyCounterexample.Quartic
