import Mathlib

/-!
# AKS Algorithm Pseudoprimes

Source: https://mathoverflow.net/questions/120886/aks-algorithm-pseudoprimes
Credit: @gw2dzs2c2b-oss

The author's clarification fixes the modulus exponent to the least positive
integer for which the multiplicative order exceeds the square of the base-two
logarithm. The upper bound on the integer witness is equivalent to the
floored upper bound in the question.
-/

namespace OMA.S_mo_120886

def HasRequiredOrder (n r : ℕ) : Prop :=
  0 < r ∧ n.Coprime r ∧
    Real.logb 2 (n : ℝ) ^ 2 < (orderOf (n : ZMod r) : ℝ)

def PolynomialCongruence (n r a : ℕ) : Prop :=
  let x : Polynomial (ZMod n) := Polynomial.X
  let c : Polynomial (ZMod n) := Polynomial.C (a : ZMod n)
  x ^ r - 1 ∣ (x + c) ^ n - (x ^ n + c)

theorem main :
    ∃ n r a : ℕ,
      1 < n ∧ ¬ n.Prime ∧
      HasRequiredOrder n r ∧ (∀ s < r, ¬ HasRequiredOrder n s) ∧
      1 ≤ a ∧ n.Coprime a ∧
      (a : ℝ) ≤ Real.sqrt (Nat.totient r : ℝ) * Real.logb 2 (n : ℝ) ∧
      PolynomialCongruence n r a := by
  sorry

end OMA.S_mo_120886
