import Mathlib

/-!
# Asymptotic count of consecutive equal Euler totients

Source: https://oeis.org/A300285 (formula section).
Credit: @ijohanne

The sequence counts positive integers strictly below each power of ten.
The conjectural exponent uses the exact constant 9/π² given in A300285.
-/

namespace OMA.S_oeis_a300285

/-- Number of positive x below 10^n for which φ(x) = φ(x+1). -/
def countEqualTotients (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (10 ^ n)).filter (fun x => x.totient = (x + 1).totient)).card

/-- The counting sequence is asymptotic to 10^((9/π²)n/3). -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (countEqualTotients n : ℝ))
      (fun n : ℕ => (10 : ℝ) ^ ((9 / Real.pi ^ 2) * (n : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a300285
