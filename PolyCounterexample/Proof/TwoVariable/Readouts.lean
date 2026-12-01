module

public import PolyCounterexample.Spec.TwoVariable
public import PolyCounterexample.Proof.Algebra.MultiStarDegree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

/-- The first coordinate polynomial is selfadjoint. -/
@[simp] theorem X_star : star X = X := star_multiVariable _

/-- The second coordinate polynomial is selfadjoint. -/
@[simp] theorem Y_star : star Y = Y := star_multiVariable _

/-- The corner polynomial is selfadjoint. -/
theorem corner_star : star corner = corner := by
  simp only [corner,multiStar_smul,star_trivial,star_mul,star_sub,star_ofNat,star_one,X_star]
  congr 1
  generalize (4:ℚ) • X = A
  noncomm_ring
  norm_num

/-- The polynomial `chi` is selfadjoint. -/
theorem chi_star : star chi = chi := by
  simp only [chi,multiStar_smul,star_trivial,star_mul,star_sub,star_ofNat,star_one,X_star]
  noncomm_ring
  module

/-- The star transposes the indices of a cell polynomial. -/
theorem cell_star (i k : Fin 8) : star (cell i k) = cell k i := by
  simp only [cell,multiStar_smul,star_trivial,star_mul,star_star,Y_star,mul_assoc]

/-- The designated symbol readouts are selfadjoint. -/
theorem symbolReadout_selfadjoint (u : Symbol) (hu : 15 ≤ u.val) :
    star (symbolReadout u) = symbolReadout u := by
  fin_cases u <;> simp only [Fin.val_mk] at hu <;>
    simp_all [symbolReadout,cell_star,star_add,add_comm]

/-- Every formal readout is the symbol readout indexed by its letter. -/
theorem formalReadout_index (l : Letter) :
    formalReadout (formalIndex l) = if l.2 then star (symbolReadout l.1) else symbolReadout l.1 := by
  obtain ⟨u,b⟩ := l
  fin_cases u <;> cases b <;>
    simp [formalReadout,formalIndex,symbolReadout,cell_star,star_add,add_comm]

/-- The polynomial `G` is selfadjoint. -/
theorem G_star : star G = G := by
  simp only [G,multiStar_smul,star_trivial,star_add,star_star]
  congr 1
  abel

/-- The two-variable polynomial `psi` is selfadjoint. -/
theorem psi_star : star psi = psi := by
  simp only [psi,multiStar_smul,star_trivial,star_add,star_one,star_pow,G_star,chi_star]

/-- The corner polynomial has degree at most three. -/
theorem corner_degree : MultiDegreeLE corner 3 := by
  have hx : MultiDegreeLE ((4:ℚ) • X) 1 := (MultiDegreeLE.variable 0).smul 4
  have h2 : MultiDegreeLE (2:Polynomial2) 1 := MultiDegreeLE.constant 2
  have h3 : MultiDegreeLE (3:Polynomial2) 1 := MultiDegreeLE.constant 3
  exact (((hx.sub MultiDegreeLE.one).mul (hx.sub h2)).mul (hx.sub h3)).smul _

/-- The polynomial `chi` has degree at most four. -/
theorem chi_degree : MultiDegreeLE chi 4 := by
  have hx : MultiDegreeLE ((4:ℚ) • X) 1 := (MultiDegreeLE.variable 0).smul 4
  have h2 : MultiDegreeLE (2:Polynomial2) 1 := MultiDegreeLE.constant 2
  have h3 : MultiDegreeLE (3:Polynomial2) 1 := MultiDegreeLE.constant 3
  exact ((hx.mul (hx.sub MultiDegreeLE.one)).mul (hx.sub h2)).mul (hx.sub h3)

/-- A one-sided path polynomial has the stated degree bound. -/
theorem pathOne_degree (a : ℕ) : MultiDegreeLE (pathOne a) (a+1) := by
  have hx : MultiDegreeLE ((4:ℚ) • X) 1 := (MultiDegreeLE.variable 0).smul 4
  have hy : MultiDegreeLE ((2^16:ℚ) • Y) 1 := (MultiDegreeLE.variable 1).smul _
  simpa only [pathOne,Nat.one_mul,Nat.add_comm] using hy.mul (hx.pow a)

/-- A two-sided path polynomial has the stated degree bound. -/
theorem pathTwo_degree (a b : ℕ) : MultiDegreeLE (pathTwo a b) (a+b+2) := by
  have hx : MultiDegreeLE ((4:ℚ) • X) 1 := (MultiDegreeLE.variable 0).smul 4
  have hy : MultiDegreeLE Y 1 := MultiDegreeLE.variable 1
  have h := (((pathOne_degree a).mul hy).smul (2^16:ℚ)).sub
    (MultiDegreeLE.one.smul ((1:ℚ)^a+2^a+3^a))
  have hf := h.mul (hx.pow b)
  dsimp only [pathTwo]
  convert hf using 1 <;> omega

/-- Each path polynomial has degree bounded by its two exponents plus two. -/
theorem path_degree (i : Fin 8) : MultiDegreeLE (path i) ((exponents i).1+(exponents i).2+2) :=
  pathTwo_degree _ _

/-- Each cell polynomial has degree bounded by its path degrees. -/
theorem cell_degree (i k : Fin 8) : MultiDegreeLE (cell i k)
    ((exponents i).1+(exponents i).2+(exponents k).1+(exponents k).2+5) := by
  have hy : MultiDegreeLE Y 1 := MultiDegreeLE.variable 1
  have h := (((path_degree i).mul hy).mul ((path_degree k).star)).smul (2^16:ℚ)
  dsimp only [cell]
  convert h using 1 <;> omega

/-- Every symbol readout has degree at most nine. -/
theorem symbolReadout_degree (u : Symbol) : MultiDegreeLE (symbolReadout u) 9 := by
  fin_cases u <;> first
    | exact (cell_degree _ _).mono (by decide)
    | exact ((cell_degree 0 6).mono (by decide)).add ((cell_degree 6 0).mono (by decide))

/-- The readout at the distinguished symbol `j` has degree at most eight. -/
theorem jReadout_degree : MultiDegreeLE (symbolReadout D.j) 8 :=
  ((cell_degree 0 6).mono (by decide)).add ((cell_degree 6 0).mono (by decide))

/-- Every formal readout has degree at most nine. -/
theorem formalReadout_degree (i : Fin 37) : MultiDegreeLE (formalReadout i) 9 := by
  unfold formalReadout
  split
  · exact symbolReadout_degree _
  · split
    · exact (symbolReadout_degree _).star
    · exact symbolReadout_degree _

end PolyCounterexample.TwoVariable
