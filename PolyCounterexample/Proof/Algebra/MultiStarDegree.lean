module

public import PolyCounterexample.Proof.Algebra.MultiStarScalar
public import PolyCounterexample.Proof.Algebra.MultiDegree

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- The star operation preserves multivariable degree bounds. -/
theorem MultiDegreeLE.star {p : MultiPolynomial n R} {k : ℕ} (hp : MultiDegreeLE p k) :
    MultiDegreeLE (star p) k := by
  intro w hw
  have hn : p.coeff (Star.star w) ≠ 0 := by
    intro h
    apply (Finsupp.mem_support_iff.mp hw)
    change Star.star (p.coeff (Star.star w)) = 0
    rw [h,star_zero]
  have h := hp (Star.star w) (Finsupp.mem_support_iff.mpr hn)
  have he : (Star.star w).length = w.length := List.length_reverse
  rwa [he] at h

end PolyCounterexample
