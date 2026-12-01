module

public import PolyCounterexample.Spec.Quartic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem quadraticEquations_count : quadraticEquations.length = 31 := by decide

theorem penalizedSymbols_count : penalizedSymbols.length = 6 := by decide

theorem quarticScale_positive : 0 < quarticScale := by unfold quarticScale; positivity

theorem omegaFlat_eq_scale : omegaFlat = 14*quarticScale := by
  unfold omegaFlat quarticScale
  have he : 4*J+126 = (4*J+125)+1 := by omega
  rw [he,pow_succ]
  ring

theorem norm14_hermitian (w : ShortWord) : star (norm14 w) = norm14 w := by
  cases w <;> simp only [norm14,star_zsmul,star_mul,star_star,star_add,star_pow]

theorem majorant14_hermitian (LR : ShortWord × ShortWord) : star (majorant14 LR) = majorant14 LR := by
  simp only [majorant14,star_sub,star_add,norm14_hermitian,star_zsmul,star_mul,star_star]
  congr 1
  congr 1
  exact add_comm _ _

theorem selectorPolynomial_hermitian : star selectorPolynomial = selectorPolynomial := by
  simp only [selectorPolynomial,star_sub,star_add,star_pow,star_zsmul,T,star_multiVariable]

theorem star_dictionary_sz : star (dictionary D.sz) = dictionary D.sz := by
  change star (T 34) = T 34
  exact star_multiVariable _

theorem hermitian_list_sum (ps : List Polynomial37) (h : ∀ p ∈ ps, star p = p) : star ps.sum = ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons,star_add,h p (by simp),ih (fun q hq => h q (by simp [hq]))]

theorem q14_hermitian : star q14 = q14 := by
  have hbin : star (quadraticEquations.map majorant14).sum = (quadraticEquations.map majorant14).sum := by
    apply hermitian_list_sum
    rintro p hp
    obtain ⟨LR,_,rfl⟩ := List.mem_map.mp hp
    exact majorant14_hermitian LR
  have hunit : star (penalizedSymbols.map (fun u => (1-star (dictionary u)*dictionary u)^2)).sum =
      (penalizedSymbols.map (fun u => (1-star (dictionary u)*dictionary u)^2)).sum := by
    apply hermitian_list_sum
    rintro p hp
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    simp only [star_pow,star_sub,star_one,star_mul,star_star]
  simp only [q14,star_add,star_zsmul,star_pow,star_sub,star_one,
    star_dictionary_sz,selectorPolynomial_hermitian,hbin,hunit]

theorem flatPolynomial_hermitian (m : ℤ) : star (flatPolynomial m) = flatPolynomial m := by
  simp only [flatPolynomial,star_add,star_neg,star_one,star_star,star_zsmul,q14_hermitian]
  abel

/-- The scaled flat quartic witness is Hermitian. -/
theorem fFlat_hermitian : star fFlat = fFlat := flatPolynomial_hermitian quarticScale

end PolyCounterexample.Quartic
