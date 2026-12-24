import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Asymptotic estimate for a random model of primes

Source: https://mathoverflow.net/questions/233199
Author: user45947

For each positive integer `x`, let `P(y)` denote the product of all primes `p ≤ y`, let
`C(x)` denote the set of residues `a ∈ {0, ..., P(⌊√x⌋) - 1}` satisfying
`gcd(n + a, P(⌊√n⌋)) ≤ n` for every `1 ≤ n ≤ x`, and define
`π_{rm_c}(x, a) = #{1 ≤ n ≤ x : gcd(n + a, P(⌊√n⌋)) = 1} - 1`. Does the expected value
`E[π_{rm_c}(x)]` over a uniformly random `a ∈ C(x)` satisfy `E[π_{rm_c}(x)] ~ x / log x`
as `x → ∞`?
-/

namespace OMA.S_mo_233199

/-- The primorial `P(y) = ∏_{p ≤ y, p prime} p`. -/
def primorial (y : ℕ) : ℕ :=
  ((Finset.Icc 1 y).filter Nat.Prime).prod id

/-- The constrained residue set of all `a ∈ {0, ..., P(⌊√x⌋) - 1}` satisfying
`gcd(n + a, P(⌊√n⌋)) ≤ n` for every `1 ≤ n ≤ x`. -/
def constrainedResidues (x : ℕ) : Finset ℕ :=
  (Finset.range (primorial (Nat.sqrt x))).filter fun a =>
    ∀ n ∈ (Finset.Icc 1 x : Finset ℕ), Nat.gcd (n + a) (primorial (Nat.sqrt n)) ≤ n

/-- The constrained random-model prime-counting function
`π_{rm_c}(x, a) = #{1 ≤ n ≤ x : gcd(n + a, P(⌊√n⌋)) = 1} - 1`. -/
noncomputable def piRmc (x a : ℕ) : ℝ :=
  (((Finset.Icc 1 x).filter fun n =>
    Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ) - 1

/-- The expected value `E[π_{rm_c}(x)]` under the uniform distribution on
`constrainedResidues x`. -/
noncomputable def expectedPiRmc (x : ℕ) : ℝ :=
  (∑ a ∈ constrainedResidues x, piRmc x a) / ((constrainedResidues x).card : ℝ)

/-- Asymptotic relation `E[π_{rm_c}(x)] ~ x / log x` as `x → ∞` for MathOverflow 233199. -/
theorem main :
    Filter.Tendsto
      (fun x : ℕ => expectedPiRmc x / ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_233199
