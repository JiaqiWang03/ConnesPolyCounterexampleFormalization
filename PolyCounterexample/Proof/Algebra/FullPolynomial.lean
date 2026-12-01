module

public import PolyCounterexample.Proof.Algebra.OriginalTrace
public import PolyCounterexample.Proof.Rigidity.FullRelations
public import PolyCounterexample.Spec.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel ThomGame.Word

set_option maxRecDepth 10000

/-- The additional root of type `(0, 2)` used in the full presentation. -/
def fullRoot13 : Root := ⟨(0, 2), by decide⟩

/-- The additional root of type `(2, 1)` used in the full presentation. -/
def fullRoot32 : Root := ⟨(2, 1), by decide⟩

/-- The additional root of type `(1, 0)` used in the full presentation. -/
def fullRoot21 : Root := ⟨(1, 0), by decide⟩

/-- An elementary Laurent matrix bundled with its subgroup membership proof. -/
def originalElementaryEL (r : Root) (c : Laurent) : LaurentEL :=
  ⟨elem r c, elem_mem_elementary r c⟩

/-- Evaluation commutes with a group homomorphism. -/
theorem eval_hom {α G K : Type*} [Group G] [Group K] (φ : G →* K) (U : α → G)
    (w : ThomGame.Word α) : eval (fun a ↦ φ (U a)) w = φ (eval U w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | false => simpa [eval, FreeGroup.lift_mk] using
        congrArg (fun q ↦ (φ (U a))⁻¹ * q) ih
    | true => simpa [eval, FreeGroup.lift_mk] using
        congrArg (fun q ↦ φ (U a) * q) ih

/-- An elementary Laurent matrix embedded in the original semidirect product. -/
def originalElem (r : Root) (c : Laurent) : OriginalBaseGroup :=
  SemidirectProduct.inl (originalElementaryEL r c)

/-- The first principal generator of the original root tuple. -/
def originalX : OriginalBaseGroup := originalElem root12 1

/-- The second principal generator of the original root tuple. -/
def originalY : OriginalBaseGroup := originalElem root23 1

/-- The twelve root entries, with the seven derived entries defined by commutators. -/
def originalRootTuple : FiniteRelations.Generator → OriginalBaseGroup :=
  ![originalX, originalY, originalZ 0, originalZ 1, originalZ 2,
    originalX * originalY * originalX⁻¹ * originalY⁻¹,
    originalX * originalZ 0 * originalX⁻¹ * (originalZ 0)⁻¹,
    originalX * originalZ 1 * originalX⁻¹ * (originalZ 1)⁻¹,
    originalX * originalZ 2 * originalX⁻¹ * (originalZ 2)⁻¹,
    originalY * originalZ 0 * originalY⁻¹ * (originalZ 0)⁻¹,
    originalY * originalZ 1 * originalY⁻¹ * (originalZ 1)⁻¹,
    originalY * originalZ 2 * originalY⁻¹ * (originalZ 2)⁻¹]

/-- Computes the `x` entry of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_x : originalRootTuple FiniteRelations.x = originalX := rfl

/-- Computes the `y` entry of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_y : originalRootTuple FiniteRelations.y = originalY := rfl

/-- Computes the `c` commutator entry of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_c : originalRootTuple FiniteRelations.c =
    originalX * originalY * originalX⁻¹ * originalY⁻¹ := rfl

/-- Computes the axis-indexed `z` entries of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_z (i : Axis) :
    originalRootTuple (FiniteRelations.z i) = originalZ i := by fin_cases i <;> rfl

/-- Computes the axis-indexed `d` commutator entries of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_d (i : Axis) :
    originalRootTuple (FiniteRelations.d i) =
      originalX * originalZ i * originalX⁻¹ * (originalZ i)⁻¹ := by
  fin_cases i <;> rfl

/-- Computes the axis-indexed `e` commutator entries of `originalRootTuple`. -/
@[simp] theorem originalRootTuple_e (i : Axis) :
    originalRootTuple (FiniteRelations.e i) =
      originalY * originalZ i * originalY⁻¹ * (originalZ i)⁻¹ := by
  fin_cases i <;> rfl

/-- Identifies each original axis root with an elementary Laurent matrix. -/
theorem originalZ_elementary (i : Axis) : originalZ i = originalElem root31 (xi i) := by
  apply congrArg SemidirectProduct.inl
  apply Subtype.ext
  rfl

/-- Inversion of an original elementary element negates its Laurent coefficient. -/
theorem originalElem_inv (r : Root) (c : Laurent) :
    (originalElem r c)⁻¹ = originalElem r (-c) := by
  rw [originalElem, ← map_inv]
  exact congrArg SemidirectProduct.inl (Subtype.ext (elem_inv r c))

/-- Negating the Laurent coefficient gives the inverse original elementary element. -/
theorem originalElem_neg (r : Root) (c : Laurent) :
    originalElem r (-c) = (originalElem r c)⁻¹ := (originalElem_inv r c).symm

/-- Elementary elements at separated roots commute in the original base group. -/
theorem originalElem_commute (r s : Root) (hrs : separated r s) (a b : Laurent) :
    Commute (originalElem r a) (originalElem s b) := by
  apply Commute.map
  exact Subtype.ext (elem_commute r s hrs a b).eq

/-- Every original elementary element has fifth power one. -/
theorem originalElem_fifth (r : Root) (c : Laurent) : originalElem r c ^ 5 = 1 := by
  rw [originalElem, ← map_pow]
  have h : originalElementaryEL r c ^ 5 = 1 := by
    apply Subtype.ext
    change elem r c ^ 5 = 1
    rw [elem_pow, five_nsmul, elem_zero]
  rw [h, map_one]

/-- Computes the commutator of adjacent original elementary elements. -/
theorem originalElem_commutator (r : Root) (a b : Laurent) :
    originalElem r a * originalElem (right r) b * (originalElem r a)⁻¹ *
      (originalElem (right r) b)⁻¹ = originalElem (across r) (a * b) := by
  simp only [originalElem, ← map_inv, ← map_mul]
  apply congrArg SemidirectProduct.inl
  exact Subtype.ext (elem_commutator r a b)

/-- Computes the reverse commutator identity across original elementary roots. -/
theorem originalElem_commutator_across (r : Root) (a b : Laurent) :
    originalElem (across r) a * originalElem (reverse (right r)) b *
      (originalElem (across r) a)⁻¹ * (originalElem (reverse (right r)) b)⁻¹ =
        originalElem r (a * b) := by
  simp only [originalElem, ← map_inv, ← map_mul]
  apply congrArg SemidirectProduct.inl
  exact Subtype.ext (elem_commutator_across r a b)

/-- The `c` entry is the elementary element at the additional root `fullRoot13`. -/
theorem originalRootTuple_c_elementary :
    originalRootTuple FiniteRelations.c = originalElem fullRoot13 1 := by
  change originalElem root12 1 * originalElem root23 1 * (originalElem root12 1)⁻¹ *
    (originalElem root23 1)⁻¹ = originalElem fullRoot13 1
  have hr : right root12 = root23 := by decide
  have ha : across root12 = fullRoot13 := by decide
  simpa only [hr, ha, one_mul] using originalElem_commutator root12 (1 : Laurent) 1

/-- Each `d` entry is an elementary element at `fullRoot32`. -/
theorem originalRootTuple_d_elementary (i : Axis) :
    originalRootTuple (FiniteRelations.d i) = originalElem fullRoot32 (-xi i) := by
  have h : originalZ i * originalX * (originalZ i)⁻¹ * originalX⁻¹ =
      originalElem fullRoot32 (xi i) := by
    rw [originalZ_elementary, originalX]
    have ha : across fullRoot32 = root31 := by decide
    have hr : reverse (right fullRoot32) = root12 := by decide
    simpa only [ha, hr, mul_one] using
      originalElem_commutator_across fullRoot32 (xi i) (1 : Laurent)
  rw [originalRootTuple_d, originalElem_neg, ← h]
  group

/-- Each `e` entry is an elementary element at `fullRoot21`. -/
theorem originalRootTuple_e_elementary (i : Axis) :
    originalRootTuple (FiniteRelations.e i) = originalElem fullRoot21 (xi i) := by
  rw [originalRootTuple_e, originalY, originalZ_elementary]
  have hr : right root23 = root31 := by decide
  have ha : across root23 = fullRoot21 := by decide
  simpa only [hr, ha, one_mul] using originalElem_commutator root23 (1 : Laurent) (xi i)

/-- The `z` entries of the original root tuple commute with one another. -/
theorem originalRootTuple_commute_z (i j : Axis) :
    Commute (originalRootTuple (FiniteRelations.z i))
      (originalRootTuple (FiniteRelations.z j)) := by
  rw [originalRootTuple_z, originalRootTuple_z, originalZ_elementary, originalZ_elementary]
  exact originalElem_commute root31 root31 (by decide) _ _

/-- The `d` entries of the original root tuple commute with one another. -/
theorem originalRootTuple_commute_d (i j : Axis) :
    Commute (originalRootTuple (FiniteRelations.d i))
      (originalRootTuple (FiniteRelations.d j)) := by
  rw [originalRootTuple_d_elementary, originalRootTuple_d_elementary]
  exact originalElem_commute fullRoot32 fullRoot32 (by decide) _ _

/-- The `e` entries of the original root tuple commute with one another. -/
theorem originalRootTuple_commute_e (i j : Axis) :
    Commute (originalRootTuple (FiniteRelations.e i))
      (originalRootTuple (FiniteRelations.e j)) := by
  rw [originalRootTuple_e_elementary, originalRootTuple_e_elementary]
  exact originalElem_commute fullRoot21 fullRoot21 (by decide) _ _

/-- The `c` and `x` entries of the original root tuple commute. -/
theorem originalRootTuple_commute_c_x :
    Commute (originalRootTuple FiniteRelations.c) (originalRootTuple FiniteRelations.x) := by
  rw [originalRootTuple_c_elementary, originalRootTuple_x, originalX]
  exact originalElem_commute fullRoot13 root12 (by decide) _ _

/-- The `c` and `y` entries of the original root tuple commute. -/
theorem originalRootTuple_commute_c_y :
    Commute (originalRootTuple FiniteRelations.c) (originalRootTuple FiniteRelations.y) := by
  rw [originalRootTuple_c_elementary, originalRootTuple_y, originalY]
  exact originalElem_commute fullRoot13 root23 (by decide) _ _

/-- Every `d` entry commutes with the `x` entry. -/
theorem originalRootTuple_commute_d_x (i : Axis) :
    Commute (originalRootTuple (FiniteRelations.d i)) (originalRootTuple FiniteRelations.x) := by
  rw [originalRootTuple_d_elementary, originalRootTuple_x, originalX]
  exact originalElem_commute fullRoot32 root12 (by decide) _ _

/-- Every `e` entry commutes with the `y` entry. -/
theorem originalRootTuple_commute_e_y (i : Axis) :
    Commute (originalRootTuple (FiniteRelations.e i)) (originalRootTuple FiniteRelations.y) := by
  rw [originalRootTuple_e_elementary, originalRootTuple_y, originalY]
  exact originalElem_commute fullRoot21 root23 (by decide) _ _

/-- Every `d` entry commutes with every `z` entry. -/
theorem originalRootTuple_commute_d_z (i j : Axis) :
    Commute (originalRootTuple (FiniteRelations.d i))
      (originalRootTuple (FiniteRelations.z j)) := by
  rw [originalRootTuple_d_elementary, originalRootTuple_z, originalZ_elementary]
  exact originalElem_commute fullRoot32 root31 (by decide) _ _

/-- Every `e` entry commutes with every `z` entry. -/
theorem originalRootTuple_commute_e_z (i j : Axis) :
    Commute (originalRootTuple (FiniteRelations.e i))
      (originalRootTuple (FiniteRelations.z j)) := by
  rw [originalRootTuple_e_elementary, originalRootTuple_z, originalZ_elementary]
  exact originalElem_commute fullRoot21 root31 (by decide) _ _

/-- The original root tuple satisfies all declared commutation relations. -/
theorem originalRootTuple_commutation (p : FiniteRelations.Generator × FiniteRelations.Generator)
    (hp : p ∈ FiniteRelations.commutationPairs) :
    Commute (originalRootTuple p.1) (originalRootTuple p.2) := by
  have within (f : Fin 3 → FiniteRelations.Generator)
      (h : ∀ i j, Commute (originalRootTuple (f i)) (originalRootTuple (f j)))
      (q : FiniteRelations.Generator × FiniteRelations.Generator)
      (hq : q ∈ FiniteRelations.withinPairs f) :
      Commute (originalRootTuple q.1) (originalRootTuple q.2) := by
    simp only [FiniteRelations.withinPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact h _ _
  simp only [FiniteRelations.commutationPairs, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · exact within FiniteRelations.z originalRootTuple_commute_z p hp
  · exact within FiniteRelations.d originalRootTuple_commute_d p hp
  · exact within FiniteRelations.e originalRootTuple_commute_e p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact originalRootTuple_commute_c_x
    · exact originalRootTuple_commute_c_y
  · obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact originalRootTuple_commute_d_x i
    · exact originalRootTuple_commute_e_y i
  · obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact originalRootTuple_commute_d_z i j
    · exact originalRootTuple_commute_e_z i j

/-- The original root tuple satisfies all declared crossing relations. -/
theorem originalRootTuple_crossing (i : Fin 7) :
    originalRootTuple (FiniteRelations.crossingA i) *
      originalRootTuple (FiniteRelations.crossingB i) =
        originalRootTuple (FiniteRelations.crossingQ i) *
          originalRootTuple (FiniteRelations.crossingB i) *
          originalRootTuple (FiniteRelations.crossingA i) := by
  fin_cases i <;>
    simp [FiniteRelations.crossingA, FiniteRelations.crossingB, FiniteRelations.crossingQ,
      originalRootTuple, FiniteRelations.x, FiniteRelations.y, FiniteRelations.z]

/-- Every original root-tuple generator has fifth power one. -/
theorem originalRootTuple_fifth (g : FiniteRelations.Generator)
    (hg : g ∈ FiniteRelations.basicEntries) : originalRootTuple g ^ 5 = 1 := by
  simp only [FiniteRelations.basicEntries, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact originalElem_fifth root12 1
  · exact originalElem_fifth root23 1
  · rw [originalRootTuple_z, originalZ_elementary]; exact originalElem_fifth root31 _
  · rw [originalRootTuple_z, originalZ_elementary]; exact originalElem_fifth root31 _
  · rw [originalRootTuple_z, originalZ_elementary]; exact originalElem_fifth root31 _

/-- All 47 root equations hold in the original base group. -/
theorem originalRootTuple_finite_equations (r : FiniteRelations.Equation)
    (hr : r ∈ FiniteRelations.equations) :
    eval originalRootTuple r.left = eval originalRootTuple r.right := by
  simp only [FiniteRelations.equations, List.mem_append, or_assoc] at hr
  rcases hr with hr | hr | hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    simpa [FiniteRelations.commuteEquation, eval, FreeGroup.lift_mk] using
      (originalRootTuple_commutation p hp).eq
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simpa [FiniteRelations.crossingEquation, eval, FreeGroup.lift_mk, mul_assoc] using
      originalRootTuple_crossing i
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    simpa only [FiniteRelations.powerEquation, FiniteRelations.eval_replicate, eval_nil] using
      originalRootTuple_fifth g hg

/-- The root of the integral shear indexed by an action generator. -/
def originalActionRoot (i : Fin 6) : Root :=
  ⟨FullRelations.actionPair i, by fin_cases i <;> decide⟩

/-- A root shear bundled as a special linear matrix. -/
def originalSpecialShear (r : Root) : Matrix.SpecialLinearGroup Axis ℤ :=
  ⟨(integralShear r).val, Matrix.det_transvection_of_ne _ _ r.property 1⟩

/-- Computes the underlying general linear matrix of an original special shear. -/
theorem originalSpecialShear_toGL (r : Root) :
    Matrix.SpecialLinearGroup.toGL (originalSpecialShear r) = integralShear r := by
  apply Units.ext
  rfl

/-- The special linear matrix implementing each original action. -/
def originalSpecialAction (i : Fin 6) : Matrix.SpecialLinearGroup Axis ℤ :=
  originalSpecialShear (originalActionRoot i)

/-- The six original actions as elements of the original base group. -/
def originalAction (i : Fin 6) : OriginalBaseGroup :=
  SemidirectProduct.inr (originalSpecialAction i)

/-- The fifteen integer relations reduce to finite computations in SL₃(ℤ). -/
theorem originalSpecialAction_relators (i : Fin 15) :
    eval originalSpecialAction (IntegerRelations.relator i) = 1 := by
  fin_cases i <;> decide

/-- Each original action satisfies the required root relators. -/
theorem originalAction_relators (i : Fin 15) :
    eval originalAction (IntegerRelations.relator i) = 1 := by
  change eval (fun j ↦ SemidirectProduct.inr (originalSpecialAction j))
    (IntegerRelations.relator i) = 1
  rw [eval_hom, originalSpecialAction_relators, map_one]

/-- Conjugation by an action entry is the corresponding Laurent exponent substitution. -/
theorem originalAction_conjugate_elem (i : Fin 6) (r : Root) (c : Laurent) :
    originalAction i * originalElem r c * (originalAction i)⁻¹ =
      originalElem r (ringAction (integralShear (originalActionRoot i)) c) := by
  change SemidirectProduct.inr (originalSpecialAction i) *
    SemidirectProduct.inl (originalElementaryEL r c) *
    (SemidirectProduct.inr (originalSpecialAction i))⁻¹ = SemidirectProduct.inl _
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  apply congrArg SemidirectProduct.inl
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map
    (ringAction (Matrix.SpecialLinearGroup.toGL (originalSpecialAction i))).toRingHom (elem r c) =
      elem r _
  rw [originalSpecialAction, originalSpecialShear_toGL, map_elem]
  rfl

/-- Computes conjugation of `originalX` by each original action. -/
theorem originalAction_conjugate_x (i : Fin 6) :
    originalAction i * originalX * (originalAction i)⁻¹ = originalX := by
  rw [originalX, originalAction_conjugate_elem, map_one]

/-- Computes conjugation of `originalY` by each original action. -/
theorem originalAction_conjugate_y (i : Fin 6) :
    originalAction i * originalY * (originalAction i)⁻¹ = originalY := by
  rw [originalY, originalAction_conjugate_elem, map_one]

/-- Computes conjugation of each original axis root by each original action. -/
theorem originalAction_conjugate_z (i : Fin 6) (k : Axis) :
    originalAction i * originalZ k * (originalAction i)⁻¹ =
      originalElem root31 (if k = (FullRelations.actionPair i).2 then
        xi k * xi (FullRelations.actionPair i).1 else xi k) := by
  rw [originalZ_elementary, originalAction_conjugate_elem]
  apply congrArg (originalElem root31)
  change ringAction (integralShear (originalActionRoot i)) (coefficient (some (k, true))) = _
  simpa [originalActionRoot, xi, source, target, signMul] using
    (shear_coefficient (originalActionRoot i) true true k)

/-- The original target word evaluates to the required product of actions. -/
theorem original_target_product (a b : Axis) :
    (originalElem fullRoot32 (-xi a))⁻¹ * originalElem fullRoot21 (xi b) *
      originalElem fullRoot32 (-xi a) * (originalElem fullRoot21 (xi b))⁻¹ =
        originalElem root31 (xi a * xi b) := by
  have hr : right fullRoot32 = fullRoot21 := by decide
  have ha : across fullRoot32 = root31 := by decide
  simpa only [originalElem_neg, inv_inv, hr, ha] using
    originalElem_commutator fullRoot32 (xi a) (xi b)

/-- The finite basic generator represented by an index in `Fin 5`. -/
def originalBasicGenerator (g : Fin 5) : FiniteRelations.Generator :=
  ![FiniteRelations.x, FiniteRelations.y, FiniteRelations.z 0,
    FiniteRelations.z 1, FiniteRelations.z 2] g

/-- The compression target written in the twelve-letter finite alphabet. -/
def originalTargetWord (i : Fin 6) : FiniteRelations.SignedWord :=
  let p := FullRelations.actionPair i
  let a := min p.1 p.2
  let b := max p.1 p.2
  [(FiniteRelations.d a, false), (FiniteRelations.e b, true),
    (FiniteRelations.d a, true), (FiniteRelations.e b, false)]

/-- Mapping the original target word agrees with its group evaluation. -/
theorem originalTargetWord_map (i : Fin 6) :
    (originalTargetWord i).map (fun p ↦ (FullRelations.finiteGenerator p.1, p.2)) =
      FullRelations.targetWord i := rfl

/-- Each original action is recovered from its target-word evaluation. -/
theorem originalAction_target (i : Fin 6) :
    eval originalRootTuple (originalTargetWord i) =
      originalElem root31
        (xi (FullRelations.actionPair i).2 * xi (FullRelations.actionPair i).1) := by
  simp only [originalTargetWord, eval, FreeGroup.lift_mk, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Bool.cond_true, Bool.cond_false, mul_one]
  rw [originalRootTuple_d_elementary, originalRootTuple_e_elementary]
  have h := original_target_product
    (min (FullRelations.actionPair i).1 (FullRelations.actionPair i).2)
    (max (FullRelations.actionPair i).1 (FullRelations.actionPair i).2)
  simp only [mul_assoc] at h ⊢
  rw [h]
  fin_cases i <;> simp [FullRelations.actionPair, mul_comm]

/-- The original actions satisfy the compression relation for the axis roots. -/
theorem originalAction_compression_z (i : Fin 6) (k : Axis) :
    originalAction i * originalZ k =
      (if FiniteRelations.z k = FiniteRelations.z (FullRelations.actionPair i).2 then
        eval originalRootTuple (originalTargetWord i) else originalZ k) * originalAction i := by
  by_cases hk : k = (FullRelations.actionPair i).2
  · have h : FiniteRelations.z k = FiniteRelations.z (FullRelations.actionPair i).2 := by rw [hk]
    rw [ite_eq_left h]
    subst k
    rw [originalAction_target]
    have hc := originalAction_conjugate_z i (FullRelations.actionPair i).2
    rw [ite_eq_left rfl] at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  · have h : FiniteRelations.z k ≠ FiniteRelations.z (FullRelations.actionPair i).2 := by
      intro h
      apply hk
      have hv := congrArg Fin.val h
      apply Fin.ext
      simp [FiniteRelations.z] at hv
      omega
    rw [ite_eq_right h]
    have hc := originalAction_conjugate_z i k
    rw [ite_eq_right hk] at hc
    exact mul_inv_eq_iff_eq_mul.mp hc

/-- The finite presentation's `x` generator differs from each `z` generator. -/
theorem finite_x_ne_z (k : Axis) : FiniteRelations.x ≠ FiniteRelations.z k := by
  intro h
  have hv := congrArg Fin.val h
  simp [FiniteRelations.x, FiniteRelations.z] at hv
  omega

/-- The finite presentation's `y` generator differs from each `z` generator. -/
theorem finite_y_ne_z (k : Axis) : FiniteRelations.y ≠ FiniteRelations.z k := by
  intro h
  have hv := congrArg Fin.val h
  simp [FiniteRelations.y, FiniteRelations.z] at hv
  omega

/-- All 30 compression equations hold in the original base group. -/
theorem originalAction_compression (i : Fin 6) (g : Fin 5) :
    originalAction i * originalRootTuple (originalBasicGenerator g) =
      (if originalBasicGenerator g = FiniteRelations.z (FullRelations.actionPair i).2 then
        eval originalRootTuple (originalTargetWord i)
        else originalRootTuple (originalBasicGenerator g)) * originalAction i := by
  fin_cases g
  · change originalAction i * originalX =
      (if FiniteRelations.x = FiniteRelations.z (FullRelations.actionPair i).2 then
        eval originalRootTuple (originalTargetWord i) else originalX) * originalAction i
    rw [ite_eq_right (finite_x_ne_z _)]
    exact mul_inv_eq_iff_eq_mul.mp (originalAction_conjugate_x i)
  · change originalAction i * originalY =
      (if FiniteRelations.y = FiniteRelations.z (FullRelations.actionPair i).2 then
        eval originalRootTuple (originalTargetWord i) else originalY) * originalAction i
    rw [ite_eq_right (finite_y_ne_z _)]
    exact mul_inv_eq_iff_eq_mul.mp (originalAction_conjugate_y i)
  · exact originalAction_compression_z i 0
  · exact originalAction_compression_z i 1
  · exact originalAction_compression_z i 2

/-- The original nineteen group elements, in the order of `FullRelations.Generator`. -/
def originalTuple : FullRelations.Generator → OriginalGamma :=
  ![originalBase (originalRootTuple 0), originalBase (originalRootTuple 1),
    originalBase (originalRootTuple 2), originalBase (originalRootTuple 3),
    originalBase (originalRootTuple 4), originalBase (originalRootTuple 5),
    originalBase (originalRootTuple 6), originalBase (originalRootTuple 7),
    originalBase (originalRootTuple 8), originalBase (originalRootTuple 9),
    originalBase (originalRootTuple 10), originalBase (originalRootTuple 11),
    originalBase (originalAction 0), originalBase (originalAction 1),
    originalBase (originalAction 2), originalBase (originalAction 3),
    originalBase (originalAction 4), originalBase (originalAction 5), originalV]

/-- Computes the reflection entry of `originalTuple`. -/
@[simp] theorem originalTuple_v : originalTuple FullRelations.v = originalV := rfl

/-- Computes the finite-presentation entries of `originalTuple`. -/
theorem originalTuple_finite (g : FiniteRelations.Generator) :
    originalTuple (FullRelations.finiteGenerator g) = originalBase (originalRootTuple g) := by
  fin_cases g <;> rfl

/-- Computes the action entries of `originalTuple`. -/
theorem originalTuple_action (i : Fin 6) :
    originalTuple (FullRelations.actionGenerator i) = originalBase (originalAction i) := by
  fin_cases i <;> rfl

/-- Computes the basic-generator entries of `originalTuple`. -/
theorem originalTuple_basic (g : Fin 5) :
    originalTuple (FullRelations.basic g) =
      originalBase (originalRootTuple (originalBasicGenerator g)) := by
  fin_cases g <;> rfl

/-- Evaluation of a target word under `originalTuple` gives its designated action. -/
theorem originalTuple_targetWord (i : Fin 6) :
    eval originalTuple (FullRelations.targetWord i) =
      originalBase (eval originalRootTuple (originalTargetWord i)) := by
  rw [← originalTargetWord_map, FullRelations.eval_map]
  have hf : originalTuple ∘ FullRelations.finiteGenerator =
      fun g ↦ originalBase (originalRootTuple g) := by
    funext g
    exact originalTuple_finite g
  rw [hf, eval_hom]

/-- Embeds each basic finite generator into the full presentation. -/
theorem originalBasic_full (g : Fin 5) :
    FullRelations.basic g = FullRelations.finiteGenerator (originalBasicGenerator g) := by
  fin_cases g <;> rfl

/-- The embedding of finite generators into full generators is injective. -/
theorem original_finiteGenerator_injective : Function.Injective FullRelations.finiteGenerator := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun x : FullRelations.Generator ↦ x.val) h

/-- The original tuple satisfies all equations inherited from the finite presentation. -/
theorem originalTuple_finite_equations (r : FiniteRelations.Equation)
    (hr : r ∈ FiniteRelations.equations) :
    eval originalTuple (FullRelations.finiteEquation r).left =
      eval originalTuple (FullRelations.finiteEquation r).right := by
  simp only [FullRelations.finiteEquation, FullRelations.eval_map]
  have hf : originalTuple ∘ FullRelations.finiteGenerator =
      fun g ↦ originalBase (originalRootTuple g) := by
    funext g
    exact originalTuple_finite g
  rw [hf, eval_hom, eval_hom, originalRootTuple_finite_equations r hr]

/-- The original tuple satisfies the integral relators in the full presentation. -/
theorem originalTuple_integer_relators (i : Fin 15) :
    eval originalTuple (FullRelations.integerEquation (IntegerRelations.relator i)).left =
      eval originalTuple (FullRelations.integerEquation (IntegerRelations.relator i)).right := by
  simp only [FullRelations.integerEquation, FullRelations.eval_map, eval_nil]
  have hf : originalTuple ∘ FullRelations.actionGenerator =
      fun j ↦ originalBase (originalAction j) := by
    funext j
    exact originalTuple_action j
  rw [hf, eval_hom, originalAction_relators, map_one]

/-- The original tuple satisfies the compression relations in the full presentation. -/
theorem originalTuple_compression (i : Fin 6) (g : Fin 5) :
    eval originalTuple (FullRelations.compressionEquation i g).left =
      eval originalTuple (FullRelations.compressionEquation i g).right := by
  simp only [FullRelations.compressionEquation, eval_append, eval_generator, apply_ite,
    originalTuple_action, originalTuple_basic]
  by_cases h : originalBasicGenerator g = FiniteRelations.z (FullRelations.actionPair i).2
  · have hf : FullRelations.basic g = FullRelations.z (FullRelations.actionPair i).2 := by
      rw [originalBasic_full, h]
      rfl
    rw [ite_eq_left hf, originalTuple_targetWord]
    have hb := originalAction_compression i g
    rw [ite_eq_left h] at hb
    simpa only [map_mul] using congrArg originalBase hb
  · have hf : FullRelations.basic g ≠ FullRelations.z (FullRelations.actionPair i).2 := by
      intro hf
      apply h
      apply original_finiteGenerator_injective
      rw [← originalBasic_full]
      exact hf
    rw [ite_eq_right hf]
    have hb := originalAction_compression i g
    rw [ite_eq_right h] at hb
    simpa only [map_mul] using congrArg originalBase hb

/-- The original `X` element belongs to the designated subgroup. -/
theorem originalX_mem : originalX ∈ originalH := by
  refine ⟨⟨xMatrix, xMatrix_mem⟩, ?_⟩
  apply SemidirectProduct.ext
  · apply Subtype.ext
    rfl
  · rfl

/-- The original `Y` element belongs to the designated subgroup. -/
theorem originalY_mem : originalY ∈ originalH := by
  refine ⟨⟨yMatrix, yMatrix_mem⟩, ?_⟩
  apply SemidirectProduct.ext
  · apply Subtype.ext
    rfl
  · rfl

/-- The original reflection commutes with every basic generator image. -/
theorem originalV_commutes_basic (g : Fin 5) :
    Commute originalV (originalTuple (FullRelations.basic g)) := by
  fin_cases g
  · exact CentralizerExtension.reflection_commutes originalH ⟨originalX, originalX_mem⟩
  · exact CentralizerExtension.reflection_commutes originalH ⟨originalY, originalY_mem⟩
  · exact originalV_commutes_z 0
  · exact originalV_commutes_z 1
  · exact originalV_commutes_z 2

/-- All 98 relations hold exactly at the original group tuple. -/
theorem originalTuple_equations98 (r : FullRelations.Equation)
    (hr : r ∈ FullRelations.equations98) :
    eval originalTuple r.left = eval originalTuple r.right := by
  rcases List.mem_append.mp hr with hr | hr
  · simp only [FullRelations.equations, List.mem_append, or_assoc] at hr
    rcases hr with hr | hr | hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact originalTuple_finite_equations q hq
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
      let j : Fin 15 := ⟨i.val, by simpa [IntegerRelations.relators] using i.isLt⟩
      have hj : IntegerRelations.relator j = w := hi
      rw [← hj]
      exact originalTuple_integer_relators j
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hi
      exact originalTuple_compression i g
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
      simpa only [FullRelations.centralizationEquation, eval_append, eval_generator,
        originalTuple_v] using (originalV_commutes_basic g).eq
  · obtain rfl := List.mem_singleton.mp hr
    simpa only [FullRelations.involutionEquation, eval_append, eval_generator, eval_nil,
      originalTuple_v] using originalV_square

end PolyCounterexample.GroupModel

namespace PolyCounterexample

open ThomGame.Word

/-- Signed words with their free-monoid multiplication. -/
abbrev FullWord := FullRelations.SignedWord

instance : Monoid FullWord :=
  inferInstanceAs (Monoid (FreeMonoid (FullRelations.Generator × Bool)))

/-- Integer noncommutative polynomials on the nineteen signed full-relation letters. -/
abbrev FullNCPolynomial := MonoidAlgebra ℤ FullWord

/-- A monomial in the full noncommutative polynomial ring. -/
def fullMonomial (w : FullWord) (c : ℤ) : FullNCPolynomial :=
  MonoidAlgebra.single w c

/-- The conjugated reflection `V = U₁₂ v U₁₂⁻¹` in the nineteen variables. -/
def fullW : FullWord :=
  generator (FullRelations.actionGenerator 0) ++ generator FullRelations.v ++
    inverse (generator (FullRelations.actionGenerator 0))

/-- The unreduced signal word `z₂⁻¹ V z₂ V` from equation (2.11). -/
def fullSignal : FullWord :=
  inverse (generator (FullRelations.z 1)) ++ fullW ++ generator (FullRelations.z 1) ++ fullW

/-- The relator `LR⁻¹` associated with a full relation `L = R`. -/
def fullRelator (r : FullRelations.Equation) : FullWord :=
  r.left ++ inverse r.right

/-- The complete penalty `2 - r - r⁻¹` associated with one relation. -/
def fullPenalty (r : FullRelations.Equation) : FullNCPolynomial :=
  2 - fullMonomial (fullRelator r) 1 - fullMonomial (inverse (fullRelator r)) 1

/-- Equation (2.11), with its coefficient kept symbolic. -/
def fullPolynomial (m : ℤ) : FullNCPolynomial :=
  -1 + fullMonomial fullSignal 1 + fullMonomial (inverse fullSignal) 1 +
    m • (FullRelations.equations98.map fullPenalty).sum

/-- The complete 98-relation polynomial `f₁₉`. -/
def f19 : FullNCPolynomial := fullPolynomial M

namespace GroupModel

open ThomGame.Compressor

/-- Evaluation of a signed word as a canonical group-algebra unitary. -/
def fullWordUnit {G : Type*} [Group G] (U : FullRelations.Generator → G) :
    FullWord →* GroupAlgebra G where
  toFun w := groupUnit (eval U w)
  map_one' := by
    change groupUnit (eval U []) = 1
    simp
  map_mul' u v := by
    change groupUnit (eval U (u ++ v)) = groupUnit (eval U u) * groupUnit (eval U v)
    simp

/-- Group-algebra evaluation for the full nineteen-variable polynomial. -/
def fullEval {G : Type*} [Group G] (U : FullRelations.Generator → G) :
    FullNCPolynomial →ₐ[ℤ] GroupAlgebra G :=
  MonoidAlgebra.lift ℤ (GroupAlgebra G) FullWord (fullWordUnit U)

/-- Evaluation of a full monomial is integer scalar multiplication by its group word unit. -/
theorem fullEval_monomial {G : Type*} [Group G] (U : FullRelations.Generator → G)
    (w : FullWord) (c : ℤ) :
    fullEval U (fullMonomial w c) = c • groupUnit (eval U w) := by
  change (MonoidAlgebra.lift ℤ (GroupAlgebra G) FullWord (fullWordUnit U))
    (MonoidAlgebra.single w c) = c • (fullWordUnit U) w
  exact MonoidAlgebra.lift_single _ _ _

/-- Expanded group-algebra evaluation of equation (2.11). -/
theorem fullEval_fullPolynomial {G : Type*} [Group G] (U : FullRelations.Generator → G)
    (m : ℤ) : fullEval U (fullPolynomial m) =
      -1 + groupUnit (eval U fullSignal) + groupUnit (eval U (inverse fullSignal)) +
        m • (FullRelations.equations98.map (fun r ↦
          2 - groupUnit (eval U (fullRelator r)) -
            groupUnit (eval U (inverse (fullRelator r))))).sum := by
  simp [fullPolynomial, fullPenalty, map_list_sum, fullEval_monomial, Function.comp_def, map_ofNat]

/-- Every full relator evaluates to one under a tuple satisfying the full relations. -/
theorem fullRelator_eq_one {G : Type*} [Group G] (U : FullRelations.Generator → G)
    (hrel : ∀ r ∈ FullRelations.equations98, eval U r.left = eval U r.right)
    (r : FullRelations.Equation) (hr : r ∈ FullRelations.equations98) :
    eval U (fullRelator r) = 1 := by
  rw [fullRelator, eval_append, eval_inverse, hrel r hr, mul_inv_cancel]

/-- Every penalty vanishes at an exact solution of all 98 relations. -/
theorem fullPenalties_eq_zero {G : Type*} [Group G] (U : FullRelations.Generator → G)
    (hrel : ∀ r ∈ FullRelations.equations98, eval U r.left = eval U r.right) :
    (FullRelations.equations98.map (fun r ↦
      (2 : GroupAlgebra G) - groupUnit (eval U (fullRelator r)) -
        groupUnit (eval U (inverse (fullRelator r))))).sum = 0 := by
  apply List.sum_eq_zero
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  rw [fullRelator_eq_one U hrel r hr, eval_inverse, fullRelator_eq_one U hrel r hr]
  norm_num

/-- An exact group solution with nontrivial signal gives `f₁₉` canonical trace `-1`. -/
theorem groupTrace_f19_of_exact {G : Type*} [Group G] (U : FullRelations.Generator → G)
    (hrel : ∀ r ∈ FullRelations.equations98, eval U r.left = eval U r.right)
    (hsig : eval U fullSignal ≠ 1) : groupTrace (fullEval U f19) = -1 := by
  have hsi : (eval U fullSignal)⁻¹ ≠ 1 := inv_ne_one.mpr hsig
  rw [f19, fullEval_fullPolynomial, fullPenalties_eq_zero U hrel, smul_zero, add_zero,
    eval_inverse, groupTrace_add, groupTrace_add, groupTrace_neg, groupTrace_one,
    groupTrace_groupUnit hsig, groupTrace_groupUnit hsi]
  norm_num

/-- Computes the axis-root entries of `originalTuple`. -/
@[simp] theorem originalTuple_z (i : Axis) :
    originalTuple (FullRelations.z i) = originalBase (originalZ i) := by
  change originalTuple (FullRelations.finiteGenerator (FiniteRelations.z i)) = _
  rw [originalTuple_finite, originalRootTuple_z]

/-- Computes the designated original action at index zero. -/
theorem originalAction_zero : originalAction 0 = originalU := by
  apply congrArg SemidirectProduct.inr
  apply Subtype.ext
  rfl

/-- Computes the shear entry of `originalTuple`. -/
@[simp] theorem originalTuple_u :
    originalTuple (FullRelations.actionGenerator 0) = originalBase originalU := by
  rw [originalTuple_action, originalAction_zero]

/-- The full signal evaluates to the already constructed nontrivial original signal. -/
theorem originalTuple_fullSignal : eval originalTuple fullSignal = originalSignal := by
  simp only [fullSignal, fullW, eval_append, eval_inverse, eval_generator, originalTuple_z,
    originalTuple_u, originalTuple_v, originalSignal, originalW]

/-- Section 2: the original group evaluation of the complete `f₁₉` has trace `-1`. -/
theorem f19_originalTrace : groupTrace (fullEval originalTuple f19) = -1 := by
  apply groupTrace_f19_of_exact (U := originalTuple) originalTuple_equations98
  rw [originalTuple_fullSignal]
  exact originalSignal_ne_one

end GroupModel

end PolyCounterexample
