module

public import PolyCounterexample.Proof.Certificates.QuarticSparse
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic.Certificate

local instance supportWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

/-- Nonzero coefficients with distinct words determine the denoted polynomial's support. -/
theorem denote_support (p : Raw) (hd : (p.map Prod.fst).Nodup)
    (hc : ∀ wc ∈ p, wc.2 ≠ 0) : (denote p).coeff.support = (p.map Prod.fst).toFinset := by
  classical
  induction p with
  | nil => simp
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    have hd' := List.nodup_cons.mp hd
    have hc' : c ≠ 0 := hc (w,c) (by simp)
    have hp := ih hd'.2 (fun v hv => hc v (by simp [hv]))
    rw [denote_cons,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_single]
    rw [Finsupp.support_add_eq, Finsupp.support_single _ hc',hp]
    · simp
    · rw [Finsupp.support_single _ hc',hp]
      simpa using hd'.1

theorem denote_card (p : Raw) (hd : (p.map Prod.fst).Nodup)
    (hc : ∀ wc ∈ p, wc.2 ≠ 0) : (denote p).coeff.support.card = p.length := by
  rw [denote_support p hd hc,List.toFinset_card_of_nodup hd,List.length_map]

theorem denote_scale_map (m : ℤ) (p : Raw) :
    denote (p.map (fun wc => (wc.1,m*wc.2))) = m • denote p := by
  rw [← scale_sound,scale,normalize_sound]

end PolyCounterexample.Quartic.Certificate
