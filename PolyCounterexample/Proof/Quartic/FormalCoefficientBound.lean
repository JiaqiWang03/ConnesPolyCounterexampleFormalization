module

public import PolyCounterexample.Spec.FormalQuartic
public import PolyCounterexample.Proof.Algebra.CoefficientNorm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

@[simp] theorem coefficientNorm_formalLetter (l : Letter) : coefficientNorm (formalLetter l) = 1 := by
  exact coefficientNorm_variable _

theorem coefficientNorm_formalShort (w : ShortWord) : coefficientNorm (formalShort w) ≤ 1 := by
  cases w with
  | one a => simp [formalShort]
  | two a b =>
    simpa only [formalShort,one_mul] using coefficientNorm_mul_le (formalLetter a) (formalLetter b)
      (le_of_eq (coefficientNorm_formalLetter a)) (le_of_eq (coefficientNorm_formalLetter b))

theorem coefficientNorm_formalShortAdj (w : ShortWord) : coefficientNorm (formalShortAdj w) ≤ 1 := by
  cases w with
  | one a => simp [formalShortAdj]
  | two a b =>
    simpa only [formalShortAdj,one_mul] using coefficientNorm_mul_le
      (formalLetter (oppositeLetter b)) (formalLetter (oppositeLetter a))
      (le_of_eq (coefficientNorm_formalLetter _)) (le_of_eq (coefficientNorm_formalLetter _))

theorem coefficientNorm_formalNorm28 (w : ShortWord) : coefficientNorm (formalNorm28 w) ≤ 28 := by
  have hprod (a : Letter) : coefficientNorm (formalLetter (oppositeLetter a)*formalLetter a) ≤ 1 := by
    simpa using coefficientNorm_mul_le (formalLetter (oppositeLetter a)) (formalLetter a)
      (le_of_eq (coefficientNorm_formalLetter _)) (le_of_eq (coefficientNorm_formalLetter _))
  cases w with
  | one a =>
    have h := coefficientNorm_zsmul 28 (formalLetter (oppositeLetter a)*formalLetter a)
    norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at h
    exact h.trans (by linarith [hprod a])
  | two a b =>
    have ha := coefficientNorm_pow_le _ (hprod a) 2
    have hb := coefficientNorm_pow_le _ (hprod b) 2
    have hadd := coefficientNorm_add ((formalLetter (oppositeLetter a)*formalLetter a)^2)
      ((formalLetter (oppositeLetter b)*formalLetter b)^2)
    have h := coefficientNorm_zsmul 14 ((formalLetter (oppositeLetter a)*formalLetter a)^2+
      (formalLetter (oppositeLetter b)*formalLetter b)^2)
    norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at ha hb h
    exact h.trans (by linarith)

theorem coefficientNorm_formalMajorant28 (LR : ShortWord × ShortWord) :
    coefficientNorm (formalMajorant28 LR) ≤ 112 := by
  have h1 := coefficientNorm_mul_le _ _ (coefficientNorm_formalShortAdj LR.1) (coefficientNorm_formalShort LR.2)
  have h2 := coefficientNorm_mul_le _ _ (coefficientNorm_formalShortAdj LR.2) (coefficientNorm_formalShort LR.1)
  have h3 := coefficientNorm_add (formalShortAdj LR.1*formalShort LR.2) (formalShortAdj LR.2*formalShort LR.1)
  have h4 := coefficientNorm_zsmul 28 (formalShortAdj LR.1*formalShort LR.2+formalShortAdj LR.2*formalShort LR.1)
  have h5 := coefficientNorm_add (formalNorm28 LR.1) (formalNorm28 LR.2)
  have h6 := coefficientNorm_sub (formalNorm28 LR.1+formalNorm28 LR.2)
    ((28:ℤ) • (formalShortAdj LR.1*formalShort LR.2+formalShortAdj LR.2*formalShort LR.1))
  norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at h1 h2 h4
  exact h6.trans (by linarith [coefficientNorm_formalNorm28 LR.1,coefficientNorm_formalNorm28 LR.2])

theorem coefficientNorm_formalSelector2 : coefficientNorm formalSelector2 ≤ 32 := by
  let z := formalLetter (plain D.z)
  let zs := formalLetter (dagger D.z)
  let sz := formalLetter (plain D.sz)
  have hz : coefficientNorm z ≤ 1 := by simp [z]
  have hzs : coefficientNorm zs ≤ 1 := by simp [zs]
  have hsz : coefficientNorm sz ≤ 1 := by simp [sz]
  have hpow := coefficientNorm_pow_le z hz 2
  have hpow' := coefficientNorm_pow_le zs hzs 2
  have hm := coefficientNorm_mul_le zs z hzs hz
  have hm' := coefficientNorm_mul_le z zs hz hzs
  have h1 := coefficientNorm_zsmul 4 (z^2)
  have h2 := coefficientNorm_zsmul 4 (zs^2)
  have h3 := coefficientNorm_zsmul 4 z
  have h4 := coefficientNorm_zsmul 4 zs
  have h5 := coefficientNorm_zsmul 3 (zs*z+z*zs)
  have h6 := coefficientNorm_zsmul 10 sz
  have ha := coefficientNorm_add ((4:ℤ) • z^2) ((4:ℤ) • zs^2)
  have hb := coefficientNorm_add ((4:ℤ) • z^2+(4:ℤ) • zs^2) ((4:ℤ) • z)
  have hc := coefficientNorm_add ((4:ℤ) • z^2+(4:ℤ) • zs^2+(4:ℤ) • z) ((4:ℤ) • zs)
  have hd := coefficientNorm_add (zs*z) (z*zs)
  have he := coefficientNorm_sub ((4:ℤ) • z^2+(4:ℤ) • zs^2+(4:ℤ) • z+(4:ℤ) • zs)
    ((3:ℤ) • (zs*z+z*zs))
  have hf := coefficientNorm_sub
    ((4:ℤ) • z^2+(4:ℤ) • zs^2+(4:ℤ) • z+(4:ℤ) • zs-(3:ℤ) • (zs*z+z*zs)) ((10:ℤ) • sz)
  norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at hpow hpow' hm hm' h1 h2 h3 h4 h5 h6
  exact hf.trans (by linarith)

theorem coefficientNorm_formalQ28 : coefficientNorm formalQ28 ≤ 19720 := by
  have hbin : coefficientNorm (quadraticEquations.map formalMajorant28).sum ≤ 3472 := by
    refine (coefficientNorm_list_sum _).trans ?_
    have h : ((quadraticEquations.map formalMajorant28).map coefficientNorm).sum ≤
        (quadraticEquations.map (fun _ => (112:ℝ))).sum := by
      simp only [List.map_map]
      apply List.sum_le_sum
      intro LR hLR
      exact coefficientNorm_formalMajorant28 LR
    exact h.trans (by norm_num [quadraticEquations])
  have hsel : coefficientNorm ((13:ℤ) • formalSelector2^2) ≤ 13312 := by
    have h := coefficientNorm_pow_le _ coefficientNorm_formalSelector2 2
    have h' := coefficientNorm_zsmul 13 (formalSelector2^2)
    norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at h h'
    linarith
  have hone : coefficientNorm (1:FormalPolynomial) = 1 := by simp [MonoidAlgebra.one_def]
  have hu (u : Symbol) : coefficientNorm ((1-formalLetter (dagger u)*formalLetter (plain u))^2) ≤ 4 := by
    have hp := coefficientNorm_mul_le (formalLetter (dagger u)) (formalLetter (plain u))
      (le_of_eq (coefficientNorm_formalLetter _)) (le_of_eq (coefficientNorm_formalLetter _))
    have hsub := coefficientNorm_sub (1:FormalPolynomial) (formalLetter (dagger u)*formalLetter (plain u))
    have hb : coefficientNorm (1-formalLetter (dagger u)*formalLetter (plain u)) ≤ 2 := by
      rw [hone] at hsub
      norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at hp
      linarith
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using coefficientNorm_pow_le _ hb 2
  have hun : coefficientNorm (penalizedSymbols.map (fun u =>
      (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum ≤ 24 := by
    refine (coefficientNorm_list_sum _).trans ?_
    have h : ((penalizedSymbols.map (fun u =>
        (1-formalLetter (dagger u)*formalLetter (plain u))^2)).map coefficientNorm).sum ≤
        (penalizedSymbols.map (fun _ => (4:ℝ))).sum := by
      simp only [List.map_map]
      exact List.sum_le_sum (fun u _ => hu u)
    exact h.trans (by norm_num [penalizedSymbols])
  have hweight := coefficientNorm_zsmul 14 ((penalizedSymbols.map (fun u =>
    (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum)
  have hsz : coefficientNorm ((1-formalLetter (plain D.sz)^2)^2) ≤ 4 := by
    have hp := coefficientNorm_pow_le (formalLetter (plain D.sz))
      (le_of_eq (coefficientNorm_formalLetter _)) 2
    have hsub := coefficientNorm_sub (1:FormalPolynomial) (formalLetter (plain D.sz)^2)
    have hb : coefficientNorm (1-formalLetter (plain D.sz)^2) ≤ 2 := by
      rw [hone] at hsub
      norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at hp
      linarith
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using coefficientNorm_pow_le _ hb 2
  have hszw := coefficientNorm_zsmul 650 ((1-formalLetter (plain D.sz)^2)^2)
  have ha := coefficientNorm_add (quadraticEquations.map formalMajorant28).sum ((13:ℤ) • formalSelector2^2)
  have hb := coefficientNorm_add ((quadraticEquations.map formalMajorant28).sum+(13:ℤ) • formalSelector2^2)
    ((14:ℤ) • (penalizedSymbols.map (fun u => (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum)
  have hc := coefficientNorm_add
    ((quadraticEquations.map formalMajorant28).sum+(13:ℤ) • formalSelector2^2+
      (14:ℤ) • (penalizedSymbols.map (fun u => (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum)
    ((650:ℤ) • (1-formalLetter (plain D.sz)^2)^2)
  norm_num only [Int.norm_eq_abs, Int.cast_ofNat, one_mul, one_pow] at hweight hszw
  exact hc.trans (by linarith)

theorem formal_coefficient_scale :
    (formalCoefficientBound:ℝ) = 3+19720*(formalScale:ℝ) := by
  have he : (2:ℝ)^(4*J+126) = 4*(2:ℝ)^(4*J+124) := by
    rw [show 4*J+126 = (4*J+124)+2 by omega,pow_add]
    ring
  simp only [formalCoefficientBound,formalScale,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,he]
  ring

/-- Bound the coefficient norm of the formal flat polynomial by its declared explicit bound. -/
theorem formal_coefficient_bound : coefficientNorm formalFFlat ≤ (formalCoefficientBound:ℝ) := by
  have h4 (a b c d : Letter) : coefficientNorm (formalLetter a*formalLetter b*formalLetter c*formalLetter d) ≤ 1 := by
    have hab := coefficientNorm_mul_le _ _ (le_of_eq (coefficientNorm_formalLetter a)) (le_of_eq (coefficientNorm_formalLetter b))
    have hc := coefficientNorm_mul_le _ _ hab (le_of_eq (coefficientNorm_formalLetter c))
    simpa using coefficientNorm_mul_le _ _ hc (le_of_eq (coefficientNorm_formalLetter d))
  have hs : coefficientNorm formalSignal ≤ 1 := h4 _ _ _ _
  have hs' : coefficientNorm formalSignalAdj ≤ 1 := h4 _ _ _ _
  have hn : coefficientNorm (-1:FormalPolynomial) = 1 := by
    rw [MonoidAlgebra.one_def,← MonoidAlgebra.single_neg,coefficientNorm_single]
    norm_num
  have hscale : 0 ≤ (formalScale:ℝ) := by
    simp only [formalScale,Int.cast_pow,Int.cast_ofNat]
    positivity
  have hq := coefficientNorm_zsmul formalScale formalQ28
  rw [Int.norm_eq_abs,abs_of_nonneg hscale] at hq
  have ha := coefficientNorm_add (-1:FormalPolynomial) formalSignal
  have hb := coefficientNorm_add (-1+formalSignal) formalSignalAdj
  have hc := coefficientNorm_add (-1+formalSignal+formalSignalAdj) (formalScale • formalQ28)
  have hm := mul_le_mul_of_nonneg_left coefficientNorm_formalQ28 hscale
  rw [formal_coefficient_scale]
  exact hc.trans (by linarith)

end PolyCounterexample.Quartic
