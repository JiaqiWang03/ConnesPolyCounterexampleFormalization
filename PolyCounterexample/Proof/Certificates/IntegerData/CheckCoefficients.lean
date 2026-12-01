module

public import PolyCounterexample.Proof.Certificates.IntegerData.Rules
public import PolyCounterexample.Proof.Certificates.IntegerData.Basis
public import PolyCounterexample.Proof.Certificates.IntegerData.Nodes
public import PolyCounterexample.Proof.Certificates.IntegerData.ArithmeticChecks
import Mathlib.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

@[expose] public section
namespace PolyCounterexample.Certificate.IntegerData

theorem coefficientsCheckedBlock0 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 0 128 = true := by decide

theorem coefficientsCheckedBlock1 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 128 128 = true := by decide

theorem coefficientsCheckedBlock2 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 256 128 = true := by decide

theorem coefficientsCheckedBlock3 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 384 128 = true := by decide

theorem coefficientsCheckedBlock4 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 512 128 = true := by decide

theorem coefficientsCheckedBlock5 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 640 128 = true := by decide

theorem coefficientsCheckedBlock6 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 768 128 = true := by decide

theorem coefficientsCheckedBlock7 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 896 128 = true := by decide

theorem coefficientsCheckedBlock8 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1024 128 = true := by decide

theorem coefficientsCheckedBlock9 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1152 128 = true := by decide

theorem coefficientsCheckedBlock10 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1280 128 = true := by decide

theorem coefficientsCheckedBlock11 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1408 128 = true := by decide

theorem coefficientsCheckedBlock12 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1536 128 = true := by decide

theorem coefficientsCheckedBlock13 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1664 128 = true := by decide

theorem coefficientsCheckedBlock14 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1792 128 = true := by decide

theorem coefficientsCheckedBlock15 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 1920 128 = true := by decide

theorem coefficientsCheckedBlock16 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2048 128 = true := by decide

theorem coefficientsCheckedBlock17 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2176 128 = true := by decide

theorem coefficientsCheckedBlock18 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2304 128 = true := by decide

theorem coefficientsCheckedBlock19 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2432 128 = true := by decide

theorem coefficientsCheckedBlock20 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2560 128 = true := by decide

theorem coefficientsCheckedBlock21 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2688 128 = true := by decide

theorem coefficientsCheckedBlock22 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2816 128 = true := by decide

theorem coefficientsCheckedBlock23 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 2944 128 = true := by decide

theorem coefficientsCheckedBlock24 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3072 128 = true := by decide

theorem coefficientsCheckedBlock25 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3200 128 = true := by decide

theorem coefficientsCheckedBlock26 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3328 128 = true := by decide

theorem coefficientsCheckedBlock27 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3456 128 = true := by decide

theorem coefficientsCheckedBlock28 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3584 128 = true := by decide

theorem coefficientsCheckedBlock29 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3712 128 = true := by decide

theorem coefficientsCheckedBlock30 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3840 128 = true := by decide

theorem coefficientsCheckedBlock31 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 3968 128 = true := by decide

theorem coefficientsCheckedBlock32 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4096 128 = true := by decide

theorem coefficientsCheckedBlock33 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4224 128 = true := by decide

theorem coefficientsCheckedBlock34 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4352 128 = true := by decide

theorem coefficientsCheckedBlock35 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4480 128 = true := by decide

theorem coefficientsCheckedBlock36 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4608 128 = true := by decide

theorem coefficientsCheckedBlock37 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4736 128 = true := by decide

theorem coefficientsCheckedBlock38 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4864 128 = true := by decide

theorem coefficientsCheckedBlock39 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 4992 128 = true := by decide

theorem coefficientsCheckedBlock40 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 5120 128 = true := by decide

theorem coefficientsCheckedBlock41 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 5248 128 = true := by decide

theorem coefficientsCheckedBlock42 : checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) 5376 79 = true := by decide

theorem coefficientsCheckedBlocks (k : Fin 43) :
    checkRange (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) (k.val * 128) (min 128 (5455 - k.val * 128)) = true := by
  fin_cases k
  · exact coefficientsCheckedBlock0
  · exact coefficientsCheckedBlock1
  · exact coefficientsCheckedBlock2
  · exact coefficientsCheckedBlock3
  · exact coefficientsCheckedBlock4
  · exact coefficientsCheckedBlock5
  · exact coefficientsCheckedBlock6
  · exact coefficientsCheckedBlock7
  · exact coefficientsCheckedBlock8
  · exact coefficientsCheckedBlock9
  · exact coefficientsCheckedBlock10
  · exact coefficientsCheckedBlock11
  · exact coefficientsCheckedBlock12
  · exact coefficientsCheckedBlock13
  · exact coefficientsCheckedBlock14
  · exact coefficientsCheckedBlock15
  · exact coefficientsCheckedBlock16
  · exact coefficientsCheckedBlock17
  · exact coefficientsCheckedBlock18
  · exact coefficientsCheckedBlock19
  · exact coefficientsCheckedBlock20
  · exact coefficientsCheckedBlock21
  · exact coefficientsCheckedBlock22
  · exact coefficientsCheckedBlock23
  · exact coefficientsCheckedBlock24
  · exact coefficientsCheckedBlock25
  · exact coefficientsCheckedBlock26
  · exact coefficientsCheckedBlock27
  · exact coefficientsCheckedBlock28
  · exact coefficientsCheckedBlock29
  · exact coefficientsCheckedBlock30
  · exact coefficientsCheckedBlock31
  · exact coefficientsCheckedBlock32
  · exact coefficientsCheckedBlock33
  · exact coefficientsCheckedBlock34
  · exact coefficientsCheckedBlock35
  · exact coefficientsCheckedBlock36
  · exact coefficientsCheckedBlock37
  · exact coefficientsCheckedBlock38
  · exact coefficientsCheckedBlock39
  · exact coefficientsCheckedBlock40
  · exact coefficientsCheckedBlock41
  · exact coefficientsCheckedBlock42

/-- Every residual coefficient, bucket, and root-word length passes its certificate check. -/
theorem coefficientsChecked (i : ℕ) (hi : i < 5455) : (fun c => coefficientCheck c && groupCheck c && (roots.get c).length ≤ 4) i = true := by
  have hk : i / 128 < 43 := by omega
  have hb := coefficientsCheckedBlocks ⟨i / 128, hk⟩
  apply checkRange_sound _ _ _ hb i <;> dsimp <;> omega

end PolyCounterexample.Certificate.IntegerData
