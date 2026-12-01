module

public import PolyCounterexample.Proof.Certificates.IntegerData.Squares
public import PolyCounterexample.Proof.Certificates.IntegerData.Gram
public import PolyCounterexample.Proof.Certificates.IntegerData.Basis
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
namespace PolyCounterexample.Certificate.IntegerData

def sumInts (f : ℕ → ℤ) (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumInts f start n + f (start + n)

def gramCheck (k : ℕ) : Bool :=
  gramEntries.get k == sumInts (fun r => (squares.get r).get (k / 121) *
    (squares.get r).get (k % 121)) 0 121

def deltaCoefficient (i : ℕ) : ℤ := if i = 0 then 12 else if i ≤ 12 then -1 else 0

def positiveBasisGenerator (i : ℕ) : Bool := i ≤ 12 && i % 2 == 1

def laplacianGram (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 0 then 6
  else if i = j ∧ positiveBasisGenerator i then 1
  else if (i = 0 ∧ positiveBasisGenerator j) ∨ (j = 0 ∧ positiveBasisGenerator i) then -1
  else 0

/-- The unnormalized residual contribution indexed by a pair of basis elements. -/
def differenceCoefficient (k : ℕ) : ℤ :=
  (residualDenominator : ℤ) * deltaCoefficient (k / 121) * deltaCoefficient (k % 121) -
    gapNumerator * laplacianGram (k / 121) (k % 121) - gramEntries.get k

def coefficientCheck (c : ℕ) : Bool :=
  residualNumerators.get c == ((coefficientGroups.get c).map differenceCoefficient).sum

def groupCheck (c : ℕ) : Bool :=
  ((coefficientGroups.get c).zipIdx).all (fun (k, position) =>
    k < 14641 && productClasses.get k == c && groupPositions.get k == position)

def positionCheck (k : ℕ) : Bool :=
  productClasses.get k < 5455 &&
    (coefficientGroups.get (productClasses.get k))[groupPositions.get k]? == some k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem arithmetic_sample : checkRange gramCheck 100 16 = true ∧
    checkRange coefficientCheck 100 128 = true ∧ checkRange groupCheck 100 128 = true ∧
    checkRange positionCheck 100 128 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem residual_augmentation : sumInts residualNumerators.get 0 5455 = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem residual_absolute_sum :
    sumInts (fun i => |residualNumerators.get i|) 0 5455 = residualL1Numerator := by decide

theorem gap_margin :
    (residualDenominator : ℤ) < 6 * (gapNumerator - 8 * residualL1Numerator) := by decide

theorem coefficient_budget :
    coefficientL1Numerator < 2 ^ 40 * (residualDenominator : ℤ) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coefficient_absolute_sum :
    sumInts (fun i => |differenceCoefficient i|) 0 14641 = coefficientL1Numerator := by decide

end PolyCounterexample.Certificate.IntegerData
