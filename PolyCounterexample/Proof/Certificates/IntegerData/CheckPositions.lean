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

theorem positionsCheckedBlock0 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 0 128 = true := by decide

theorem positionsCheckedBlock1 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 128 128 = true := by decide

theorem positionsCheckedBlock2 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 256 128 = true := by decide

theorem positionsCheckedBlock3 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 384 128 = true := by decide

theorem positionsCheckedBlock4 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 512 128 = true := by decide

theorem positionsCheckedBlock5 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 640 128 = true := by decide

theorem positionsCheckedBlock6 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 768 128 = true := by decide

theorem positionsCheckedBlock7 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 896 128 = true := by decide

theorem positionsCheckedBlock8 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1024 128 = true := by decide

theorem positionsCheckedBlock9 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1152 128 = true := by decide

theorem positionsCheckedBlock10 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1280 128 = true := by decide

theorem positionsCheckedBlock11 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1408 128 = true := by decide

theorem positionsCheckedBlock12 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1536 128 = true := by decide

theorem positionsCheckedBlock13 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1664 128 = true := by decide

theorem positionsCheckedBlock14 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1792 128 = true := by decide

theorem positionsCheckedBlock15 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 1920 128 = true := by decide

theorem positionsCheckedBlock16 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2048 128 = true := by decide

theorem positionsCheckedBlock17 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2176 128 = true := by decide

theorem positionsCheckedBlock18 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2304 128 = true := by decide

theorem positionsCheckedBlock19 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2432 128 = true := by decide

theorem positionsCheckedBlock20 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2560 128 = true := by decide

theorem positionsCheckedBlock21 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2688 128 = true := by decide

theorem positionsCheckedBlock22 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2816 128 = true := by decide

theorem positionsCheckedBlock23 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 2944 128 = true := by decide

theorem positionsCheckedBlock24 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3072 128 = true := by decide

theorem positionsCheckedBlock25 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3200 128 = true := by decide

theorem positionsCheckedBlock26 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3328 128 = true := by decide

theorem positionsCheckedBlock27 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3456 128 = true := by decide

theorem positionsCheckedBlock28 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3584 128 = true := by decide

theorem positionsCheckedBlock29 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3712 128 = true := by decide

theorem positionsCheckedBlock30 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3840 128 = true := by decide

theorem positionsCheckedBlock31 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 3968 128 = true := by decide

theorem positionsCheckedBlock32 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4096 128 = true := by decide

theorem positionsCheckedBlock33 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4224 128 = true := by decide

theorem positionsCheckedBlock34 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4352 128 = true := by decide

theorem positionsCheckedBlock35 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4480 128 = true := by decide

theorem positionsCheckedBlock36 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4608 128 = true := by decide

theorem positionsCheckedBlock37 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4736 128 = true := by decide

theorem positionsCheckedBlock38 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4864 128 = true := by decide

theorem positionsCheckedBlock39 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 4992 128 = true := by decide

theorem positionsCheckedBlock40 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5120 128 = true := by decide

theorem positionsCheckedBlock41 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5248 128 = true := by decide

theorem positionsCheckedBlock42 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5376 128 = true := by decide

theorem positionsCheckedBlock43 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5504 128 = true := by decide

theorem positionsCheckedBlock44 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5632 128 = true := by decide

theorem positionsCheckedBlock45 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5760 128 = true := by decide

theorem positionsCheckedBlock46 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 5888 128 = true := by decide

theorem positionsCheckedBlock47 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6016 128 = true := by decide

theorem positionsCheckedBlock48 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6144 128 = true := by decide

theorem positionsCheckedBlock49 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6272 128 = true := by decide

theorem positionsCheckedBlock50 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6400 128 = true := by decide

theorem positionsCheckedBlock51 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6528 128 = true := by decide

theorem positionsCheckedBlock52 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6656 128 = true := by decide

theorem positionsCheckedBlock53 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6784 128 = true := by decide

theorem positionsCheckedBlock54 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 6912 128 = true := by decide

theorem positionsCheckedBlock55 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7040 128 = true := by decide

theorem positionsCheckedBlock56 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7168 128 = true := by decide

theorem positionsCheckedBlock57 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7296 128 = true := by decide

theorem positionsCheckedBlock58 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7424 128 = true := by decide

theorem positionsCheckedBlock59 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7552 128 = true := by decide

theorem positionsCheckedBlock60 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7680 128 = true := by decide

theorem positionsCheckedBlock61 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7808 128 = true := by decide

theorem positionsCheckedBlock62 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 7936 128 = true := by decide

theorem positionsCheckedBlock63 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8064 128 = true := by decide

theorem positionsCheckedBlock64 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8192 128 = true := by decide

theorem positionsCheckedBlock65 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8320 128 = true := by decide

theorem positionsCheckedBlock66 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8448 128 = true := by decide

theorem positionsCheckedBlock67 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8576 128 = true := by decide

theorem positionsCheckedBlock68 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8704 128 = true := by decide

theorem positionsCheckedBlock69 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8832 128 = true := by decide

theorem positionsCheckedBlock70 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 8960 128 = true := by decide

theorem positionsCheckedBlock71 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9088 128 = true := by decide

theorem positionsCheckedBlock72 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9216 128 = true := by decide

theorem positionsCheckedBlock73 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9344 128 = true := by decide

theorem positionsCheckedBlock74 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9472 128 = true := by decide

theorem positionsCheckedBlock75 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9600 128 = true := by decide

theorem positionsCheckedBlock76 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9728 128 = true := by decide

theorem positionsCheckedBlock77 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9856 128 = true := by decide

theorem positionsCheckedBlock78 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 9984 128 = true := by decide

theorem positionsCheckedBlock79 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10112 128 = true := by decide

theorem positionsCheckedBlock80 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10240 128 = true := by decide

theorem positionsCheckedBlock81 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10368 128 = true := by decide

theorem positionsCheckedBlock82 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10496 128 = true := by decide

theorem positionsCheckedBlock83 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10624 128 = true := by decide

theorem positionsCheckedBlock84 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10752 128 = true := by decide

theorem positionsCheckedBlock85 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 10880 128 = true := by decide

theorem positionsCheckedBlock86 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11008 128 = true := by decide

theorem positionsCheckedBlock87 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11136 128 = true := by decide

theorem positionsCheckedBlock88 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11264 128 = true := by decide

theorem positionsCheckedBlock89 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11392 128 = true := by decide

theorem positionsCheckedBlock90 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11520 128 = true := by decide

theorem positionsCheckedBlock91 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11648 128 = true := by decide

theorem positionsCheckedBlock92 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11776 128 = true := by decide

theorem positionsCheckedBlock93 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 11904 128 = true := by decide

theorem positionsCheckedBlock94 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12032 128 = true := by decide

theorem positionsCheckedBlock95 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12160 128 = true := by decide

theorem positionsCheckedBlock96 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12288 128 = true := by decide

theorem positionsCheckedBlock97 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12416 128 = true := by decide

theorem positionsCheckedBlock98 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12544 128 = true := by decide

theorem positionsCheckedBlock99 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12672 128 = true := by decide

theorem positionsCheckedBlock100 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12800 128 = true := by decide

theorem positionsCheckedBlock101 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 12928 128 = true := by decide

theorem positionsCheckedBlock102 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13056 128 = true := by decide

theorem positionsCheckedBlock103 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13184 128 = true := by decide

theorem positionsCheckedBlock104 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13312 128 = true := by decide

theorem positionsCheckedBlock105 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13440 128 = true := by decide

theorem positionsCheckedBlock106 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13568 128 = true := by decide

theorem positionsCheckedBlock107 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13696 128 = true := by decide

theorem positionsCheckedBlock108 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13824 128 = true := by decide

theorem positionsCheckedBlock109 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 13952 128 = true := by decide

theorem positionsCheckedBlock110 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 14080 128 = true := by decide

theorem positionsCheckedBlock111 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 14208 128 = true := by decide

theorem positionsCheckedBlock112 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 14336 128 = true := by decide

theorem positionsCheckedBlock113 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 14464 128 = true := by decide

theorem positionsCheckedBlock114 : checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) 14592 49 = true := by decide

theorem positionsCheckedBlocks (k : Fin 115) :
    checkRange (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) (k.val * 128) (min 128 (14641 - k.val * 128)) = true := by
  fin_cases k
  · exact positionsCheckedBlock0
  · exact positionsCheckedBlock1
  · exact positionsCheckedBlock2
  · exact positionsCheckedBlock3
  · exact positionsCheckedBlock4
  · exact positionsCheckedBlock5
  · exact positionsCheckedBlock6
  · exact positionsCheckedBlock7
  · exact positionsCheckedBlock8
  · exact positionsCheckedBlock9
  · exact positionsCheckedBlock10
  · exact positionsCheckedBlock11
  · exact positionsCheckedBlock12
  · exact positionsCheckedBlock13
  · exact positionsCheckedBlock14
  · exact positionsCheckedBlock15
  · exact positionsCheckedBlock16
  · exact positionsCheckedBlock17
  · exact positionsCheckedBlock18
  · exact positionsCheckedBlock19
  · exact positionsCheckedBlock20
  · exact positionsCheckedBlock21
  · exact positionsCheckedBlock22
  · exact positionsCheckedBlock23
  · exact positionsCheckedBlock24
  · exact positionsCheckedBlock25
  · exact positionsCheckedBlock26
  · exact positionsCheckedBlock27
  · exact positionsCheckedBlock28
  · exact positionsCheckedBlock29
  · exact positionsCheckedBlock30
  · exact positionsCheckedBlock31
  · exact positionsCheckedBlock32
  · exact positionsCheckedBlock33
  · exact positionsCheckedBlock34
  · exact positionsCheckedBlock35
  · exact positionsCheckedBlock36
  · exact positionsCheckedBlock37
  · exact positionsCheckedBlock38
  · exact positionsCheckedBlock39
  · exact positionsCheckedBlock40
  · exact positionsCheckedBlock41
  · exact positionsCheckedBlock42
  · exact positionsCheckedBlock43
  · exact positionsCheckedBlock44
  · exact positionsCheckedBlock45
  · exact positionsCheckedBlock46
  · exact positionsCheckedBlock47
  · exact positionsCheckedBlock48
  · exact positionsCheckedBlock49
  · exact positionsCheckedBlock50
  · exact positionsCheckedBlock51
  · exact positionsCheckedBlock52
  · exact positionsCheckedBlock53
  · exact positionsCheckedBlock54
  · exact positionsCheckedBlock55
  · exact positionsCheckedBlock56
  · exact positionsCheckedBlock57
  · exact positionsCheckedBlock58
  · exact positionsCheckedBlock59
  · exact positionsCheckedBlock60
  · exact positionsCheckedBlock61
  · exact positionsCheckedBlock62
  · exact positionsCheckedBlock63
  · exact positionsCheckedBlock64
  · exact positionsCheckedBlock65
  · exact positionsCheckedBlock66
  · exact positionsCheckedBlock67
  · exact positionsCheckedBlock68
  · exact positionsCheckedBlock69
  · exact positionsCheckedBlock70
  · exact positionsCheckedBlock71
  · exact positionsCheckedBlock72
  · exact positionsCheckedBlock73
  · exact positionsCheckedBlock74
  · exact positionsCheckedBlock75
  · exact positionsCheckedBlock76
  · exact positionsCheckedBlock77
  · exact positionsCheckedBlock78
  · exact positionsCheckedBlock79
  · exact positionsCheckedBlock80
  · exact positionsCheckedBlock81
  · exact positionsCheckedBlock82
  · exact positionsCheckedBlock83
  · exact positionsCheckedBlock84
  · exact positionsCheckedBlock85
  · exact positionsCheckedBlock86
  · exact positionsCheckedBlock87
  · exact positionsCheckedBlock88
  · exact positionsCheckedBlock89
  · exact positionsCheckedBlock90
  · exact positionsCheckedBlock91
  · exact positionsCheckedBlock92
  · exact positionsCheckedBlock93
  · exact positionsCheckedBlock94
  · exact positionsCheckedBlock95
  · exact positionsCheckedBlock96
  · exact positionsCheckedBlock97
  · exact positionsCheckedBlock98
  · exact positionsCheckedBlock99
  · exact positionsCheckedBlock100
  · exact positionsCheckedBlock101
  · exact positionsCheckedBlock102
  · exact positionsCheckedBlock103
  · exact positionsCheckedBlock104
  · exact positionsCheckedBlock105
  · exact positionsCheckedBlock106
  · exact positionsCheckedBlock107
  · exact positionsCheckedBlock108
  · exact positionsCheckedBlock109
  · exact positionsCheckedBlock110
  · exact positionsCheckedBlock111
  · exact positionsCheckedBlock112
  · exact positionsCheckedBlock113
  · exact positionsCheckedBlock114

/-- Every basis-pair position is consistent and its derivation depth is at most ten. -/
theorem positionsChecked (i : ℕ) (hi : i < 14641) : (fun k => positionCheck k && (nodes.get (productNodes.get k)).depth ≤ 10) i = true := by
  have hk : i / 128 < 115 := by omega
  have hb := positionsCheckedBlocks ⟨i / 128, hk⟩
  apply checkRange_sound _ _ _ hb i <;> dsimp <;> omega

end PolyCounterexample.Certificate.IntegerData
