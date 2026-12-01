module

public import PolyCounterexample.Spec.FormalQuartic
public import PolyCounterexample.Proof.Algebra.MultiDegree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem formalLetter_degree (l : Letter) : MultiDegreeLE (formalLetter l) 1 :=
  MultiDegreeLE.variable _

theorem formalShort_degree (w : ShortWord) : MultiDegreeLE (formalShort w) 2 := by
  cases w with
  | one a => exact (formalLetter_degree a).mono (by decide)
  | two a b => exact (formalLetter_degree a).mul (formalLetter_degree b)

theorem formalShortAdj_degree (w : ShortWord) : MultiDegreeLE (formalShortAdj w) 2 := by
  cases w with
  | one a => exact (formalLetter_degree (oppositeLetter a)).mono (by decide)
  | two a b => exact (formalLetter_degree (oppositeLetter b)).mul (formalLetter_degree (oppositeLetter a))

theorem formalNorm28_degree (w : ShortWord) : MultiDegreeLE (formalNorm28 w) 4 := by
  have hprod (a : Letter) := (formalLetter_degree (oppositeLetter a)).mul (formalLetter_degree a)
  cases w with
  | one a => exact ((hprod a).mono (by decide)).zsmul 28
  | two a b => exact (((hprod a).pow 2).add ((hprod b).pow 2)).zsmul 14

theorem formalMajorant28_degree (LR : ShortWord × ShortWord) : MultiDegreeLE (formalMajorant28 LR) 4 :=
  ((formalNorm28_degree LR.1).add (formalNorm28_degree LR.2)).sub
    ((((formalShortAdj_degree LR.1).mul (formalShort_degree LR.2)).add
      ((formalShortAdj_degree LR.2).mul (formalShort_degree LR.1))).zsmul 28)

theorem formalSelector2_degree : MultiDegreeLE formalSelector2 2 := by
  have hz := formalLetter_degree (plain D.z)
  have hzs := formalLetter_degree (dagger D.z)
  have hsz := formalLetter_degree (plain D.sz)
  exact (((((hz.pow 2).zsmul 4).add ((hzs.pow 2).zsmul 4)).add
    ((hz.mono (by decide)).zsmul 4)).add ((hzs.mono (by decide)).zsmul 4)).sub
      (((hzs.mul hz).add (hz.mul hzs)).zsmul 3) |>.sub ((hsz.mono (by decide)).zsmul 10)

theorem formalQ28_degree : MultiDegreeLE formalQ28 4 := by
  have hbin : MultiDegreeLE (quadraticEquations.map formalMajorant28).sum 4 := by
    apply MultiDegreeLE.listSum
    intro p hp
    obtain ⟨LR,_,rfl⟩ := List.mem_map.mp hp
    exact formalMajorant28_degree LR
  have hun : MultiDegreeLE (penalizedSymbols.map (fun u =>
      (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum 4 := by
    apply MultiDegreeLE.listSum
    intro p hp
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    exact (MultiDegreeLE.one.sub ((formalLetter_degree (dagger u)).mul (formalLetter_degree (plain u)))).pow 2
  have hsz : MultiDegreeLE ((1-formalLetter (plain D.sz)^2)^2) 4 :=
    (MultiDegreeLE.one.sub ((formalLetter_degree (plain D.sz)).pow 2)).pow 2
  exact ((hbin.add ((formalSelector2_degree.pow 2).zsmul 13)).add (hun.zsmul 14)).add (hsz.zsmul 650)

/-- The formal flat polynomial has total degree at most four. -/
theorem formalFFlat_degree : MultiDegreeLE formalFFlat 4 := by
  have h4 (a b c d : Letter) : MultiDegreeLE (formalLetter a*formalLetter b*formalLetter c*formalLetter d) 4 :=
    (((formalLetter_degree a).mul (formalLetter_degree b)).mul (formalLetter_degree c)).mul (formalLetter_degree d)
  have hs : MultiDegreeLE formalSignal 4 := h4 _ _ _ _
  have hs' : MultiDegreeLE formalSignalAdj 4 := h4 _ _ _ _
  exact ((MultiDegreeLE.one.neg.add hs).add hs').add (formalQ28_degree.zsmul formalScale)

end PolyCounterexample.Quartic
