module

public import PolyCounterexample.Proof.OperatorAlgebra.RegularTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]
local instance : DecidableEq G := Classical.decEq G

/-- Right translation, commuting with the left regular representation. -/
def rightRegular (g : G) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  (hilbertPermutation (Equiv.mulRight g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Right translation acts by precomposition with right multiplication. -/
@[simp] theorem rightRegular_apply (g : G) (f : GroupHilbert G) (h : G) :
    rightRegular g f h = f (h*g) := by
  change f (h*(g⁻¹)⁻¹) = _
  rw [inv_inv]

/-- Right translation sends a delta vector to the appropriately translated delta vector. -/
theorem rightRegular_delta (g h : G) : rightRegular g (delta h) = delta (h*g⁻¹) := by
  apply lp.ext
  funext k
  simp only [rightRegular_apply,delta_apply]
  congr 1
  exact propext mul_inv_eq_iff_eq_mul.symm

/-- Left and right translations commute. -/
theorem left_right_commute (g h : G) : Commute (leftRegular g) (rightRegular h) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext k
  change leftRegular g (rightRegular h f) k = rightRegular h (leftRegular g f) k
  simp [mul_assoc]

/-- The group von Neumann algebra: the bicommutant of its left regular operators. -/
def groupVonNeumann (G : Type*) [Group G] : VonNeumannAlgebra (GroupHilbert G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftRegular (G := G))) : Set _)
  centralizer_centralizer' := by
    let B : StarSubalgebra ℂ (GroupHilbert G →L[ℂ] GroupHilbert G) :=
      StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
        (Set.range (leftRegular (G := G))) : Set _)
    change Set.centralizer (Set.centralizer (B : Set (GroupHilbert G →L[ℂ] GroupHilbert G))) =
      (B : Set (GroupHilbert G →L[ℂ] GroupHilbert G))
    dsimp only [B]
    rw [StarSubalgebra.coe_centralizer_centralizer]
    simp only [Set.centralizer_centralizer_centralizer]

/-- Every left translation belongs to the group von Neumann algebra. -/
theorem leftRegular_mem (g : G) : leftRegular g ∈ groupVonNeumann G := by
  change leftRegular g ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftRegular (G := G))) : Set _)
  rw [← SetLike.mem_coe,StarSubalgebra.coe_centralizer_centralizer]
  exact Set.subset_centralizer_centralizer (Or.inl ⟨g,rfl⟩)

/-- Every right translation belongs to the commutant of the left regular representation. -/
theorem rightRegular_mem_commutant (g : G) :
    rightRegular g ∈ StarSubalgebra.centralizer ℂ (Set.range (leftRegular (G := G))) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨h,rfl⟩
  exact ⟨(left_right_commute h g).eq,by rw [leftRegular_star]; exact (left_right_commute h⁻¹ g).eq⟩

/-- Operators in the group von Neumann algebra commute with all right translations. -/
theorem groupVonNeumann_commutes_right {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (g : G) : Commute T (rightRegular g) := by
  have h := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hT) (rightRegular g) (rightRegular_mem_commutant g)
  exact h.1.symm

/-- Right covariance expresses the value on any delta vector using the value at the identity. -/
theorem groupVonNeumann_delta {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (g : G) : T (delta g) = rightRegular g⁻¹ (T (delta 1)) := by
  have hd : delta g = rightRegular g⁻¹ (delta 1) := by rw [rightRegular_delta,inv_inv,one_mul]
  rw [hd]
  exact congrArg (fun A : GroupHilbert G →L[ℂ] GroupHilbert G => A (delta 1))
    (groupVonNeumann_commutes_right hT g⁻¹).eq

/-- The adjoint coefficients at the identity are conjugates of the original coefficients. -/
theorem groupVonNeumann_adjoint_delta {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (g : G) :
    (star T) (delta 1) g = star (T (delta 1) g⁻¹) := by
  calc
    _ = inner ℂ (delta g) ((star T) (delta 1)) := by
      change _ = inner ℂ (lp.single 2 g 1) _
      rw [lp.inner_single_left]
      simp
    _ = inner ℂ (T (delta g)) (delta 1) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    _ = star (T (delta 1) g⁻¹) := by
      rw [groupVonNeumann_delta hT,delta,lp.inner_single_right]
      simp

/-- The trace of a product has a convolution formula in the identity-vector coefficients. -/
theorem groupVonNeumann_trace_product {S T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hS : S ∈ groupVonNeumann G) :
    regularTrace (S*T) = ∑' g : G, S (delta 1) g⁻¹ * T (delta 1) g := by
  change inner ℂ (delta 1) (S (T (delta 1))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum]
  apply tsum_congr
  intro g
  rw [← ContinuousLinearMap.star_eq_adjoint,groupVonNeumann_adjoint_delta hS]
  simp [inner,mul_comm]

/-- The canonical trace is tracial on the group von Neumann algebra. -/
theorem groupVonNeumann_trace_commute {S T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hS : S ∈ groupVonNeumann G) (hT : T ∈ groupVonNeumann G) :
    regularTrace (S*T) = regularTrace (T*S) := by
  rw [groupVonNeumann_trace_product hS,groupVonNeumann_trace_product hT]
  calc
    _ = ∑' g : G, T (delta 1) ((g⁻¹)⁻¹)*S (delta 1) g⁻¹ := by
      apply tsum_congr
      intro g
      simp [mul_comm]
    _ = _ := (Equiv.inv G).tsum_eq (fun g => T (delta 1) g⁻¹*S (delta 1) g)

end PolyCounterexample.GroupModel
