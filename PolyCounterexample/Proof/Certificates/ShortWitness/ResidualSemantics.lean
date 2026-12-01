module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Arithmetic
public import PolyCounterexample.Proof.Certificates.ShortWitness.Matrices
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.All
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.All
public import PolyCounterexample.Proof.Certificates.ShortWitness.Distinct
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- Forget the derivation paths and retain the sparse coefficients of a residual class. -/
def RawPoly.ofResidualClass (c : RawResidualClass) : RawPoly :=
  c.terms.map fun t ↦ (t.word, t.coefficient)

/-- Concatenate the sparse terms of all residual classes. -/
def rawOriginalPolynomial : RawPoly := rawResidualClasses.flatMap RawPoly.ofResidualClass

/-- Normalize the concatenated residual data. -/
def rawResidualPolynomial : RawPoly := RawPoly.normalize rawOriginalPolynomial

/-- The residual element of the certificate ring denoted by the normalized data. -/
noncomputable def rawResidualRing : CertificateRing := rawResidualPolynomial.eval

def rawResidualTermCount : ℕ :=
  (rawResidualClasses.map fun c ↦ c.terms.length).sum

def rawResidualComparisonCount : ℕ :=
  (rawResidualClasses.map fun c ↦ c.terms.length - 1).sum

def RawResidualClass.zeroSumCheck (c : RawResidualClass) : Bool :=
  (c.terms.map fun t ↦ t.coefficient).sum == 0

def RawResidualClass.imageCheck (c : RawResidualClass) : Bool :=
  (c.terms.all fun t ↦ rawMatrixWord t.word == c.matrix) &&
    (rawMatrixWord c.representative == c.matrix)

def RawResidualClass.representativeCheck (c : RawResidualClass) : Bool :=
  match c.terms with
  | [] => false
  | t :: _ => t.word == c.representative && t.path.isEmpty

/-- Check both the length bound and the group identity for every path in a residual class. -/
def RawResidualClass.pathCheck (c : RawResidualClass) : Bool :=
  c.terms.all fun t ↦ decide (t.path.length ≤ 13) &&
    decide (c.pathSemantics t = c.representative.toGroup⁻¹ * t.word.toGroup)

def rawResidualBudget : ℚ := residualListBudget rawResidualClasses

def rawResidualWords : List RawWord := rawOriginalPolynomial.map Prod.fst

theorem rawResidualClasses_length : rawResidualClasses.length = 2928 := by
  decide +kernel

theorem rawResidual_term_count : rawResidualTermCount = 9692 := by
  decide +kernel

theorem rawResidual_comparison_count : rawResidualComparisonCount = 6764 := by
  decide +kernel

theorem rawResidual_zero_sums :
    rawResidualClasses.all RawResidualClass.zeroSumCheck = true := by
  exact residualLedger_zero

theorem rawResidual_images :
    rawResidualClasses.all RawResidualClass.imageCheck = true := by
  decide +kernel

theorem rawResidual_representatives :
    rawResidualClasses.all RawResidualClass.representativeCheck = true := by
  decide +kernel

/-- Every residual path satisfies both the length bound and its comparison-word identity. -/
theorem rawResidual_paths :
    rawResidualClasses.all RawResidualClass.pathCheck = true := by
  rw [List.all_eq_true]
  intro c hc
  have he := List.all_eq_true.mp residualPaths_checked c hc
  have hl := List.all_eq_true.mp residualLedger_short c hc
  rw [RawResidualClass.pathCheck, List.all_eq_true]
  intro t ht
  simp only [Bool.and_eq_true]
  exact ⟨List.all_eq_true.mp hl t ht, List.all_eq_true.mp he t ht⟩

theorem rawResidual_reduced :
    rawResidualClasses.all (fun c ↦ c.terms.all fun t ↦
      decide (t.word.reduce = t.word) && decide (t.coefficient ≠ 0)) = true := by
  exact residualWords_reduced

theorem rawResidual_words_nodup : rawResidualWords.Nodup := by
  simpa [rawResidualWords, rawOriginalPolynomial, RawPoly.ofResidualClass,
    residualWordTable, List.map_flatMap, List.map_map, Function.comp_def] using residualWordTable_nodup

/-- The raw residual ledger has the prescribed short-certificate budget. -/
theorem rawResidual_budget : rawResidualBudget = shortCertificateBudget := by
  exact residualLedger_budget

end PolyCounterexample.Blueprint.ShortWitness
