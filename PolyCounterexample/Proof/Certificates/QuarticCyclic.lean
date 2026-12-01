module

public import PolyCounterexample.Spec.QuarticCyclic
public import PolyCounterexample.Proof.Certificates.QuarticSparse
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

/-- Index of the least cyclic rotation, found without changing any coefficient. -/
def leastRotationIndex (w : MultiWord 37) : ℕ :=
  (List.range w.toList.length).foldl (fun i j =>
    if compare (w.toList.rotate j) (w.toList.rotate i) = .lt then j else i) 0

/-- The lexicographically least cyclic rotation of a word. -/
def cyclicKey (w : MultiWord 37) : MultiWord 37 :=
  FreeMonoid.ofList (w.toList.rotate (leastRotationIndex w))

/-- Replace every word by its cyclic key and normalize the resulting coefficients. -/
def cyclicRaw (p : Raw) : Raw := normalize (p.map (fun wc => (cyclicKey wc.1,wc.2)))

theorem cyclicKey_difference (w : MultiWord 37) (c : GaussianInt) :
    MonoidAlgebra.single w c-MonoidAlgebra.single (cyclicKey w) c ∈ cyclicSpan := by
  let n := leastRotationIndex w % w.toList.length
  let a := FreeMonoid.ofList (w.toList.take n)
  let b := FreeMonoid.ofList (w.toList.drop n)
  have hw : a*b = w := by
    change FreeMonoid.ofList (w.toList.take n ++ w.toList.drop n) = w
    rw [List.take_append_drop,FreeMonoid.ofList_toList]
  have hk : b*a = cyclicKey w := by
    change FreeMonoid.ofList (w.toList.drop n ++ w.toList.take n) =
      FreeMonoid.ofList (w.toList.rotate (leastRotationIndex w))
    rw [List.rotate_eq_drop_append_take_mod]
  apply Submodule.subset_span
  refine ⟨MonoidAlgebra.single a c,MonoidAlgebra.single b 1,?_⟩
  simp only [MonoidAlgebra.single_mul_single,mul_one,one_mul,hw,hk]

/-- Cyclic normalization changes a denotation only by an element of the cyclic span. -/
theorem cyclicRaw_difference (p : Raw) : denote p-denote (cyclicRaw p) ∈ cyclicSpan := by
  unfold cyclicRaw
  rw [normalize_sound]
  induction p with
  | nil => simpa using cyclicSpan.zero_mem
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    simp only [List.map_cons,denote_cons]
    have he : MonoidAlgebra.single w c + denote ps -
        (MonoidAlgebra.single (cyclicKey w) c + denote (ps.map (fun wc => (cyclicKey wc.1,wc.2)))) =
        (MonoidAlgebra.single w c-MonoidAlgebra.single (cyclicKey w) c) +
        (denote ps-denote (ps.map (fun wc => (cyclicKey wc.1,wc.2)))) := by abel
    rw [he]
    exact cyclicSpan.add_mem (cyclicKey_difference w c) ih

/-- Equality of cyclic normal forms certifies cyclic equivalence of denotations. -/
theorem same_cyclicRaw (p q : Raw) (h : cyclicRaw p = cyclicRaw q) :
    CyclicEquivalent (denote p) (denote q) := by
  have hp := cyclicRaw_difference p
  have hq := cyclicRaw_difference q
  rw [h] at hp
  have hs := cyclicSpan.sub_mem hp hq
  simpa only [CyclicEquivalent,sub_sub_sub_cancel_right] using hs

end PolyCounterexample.Quartic.Certificate
