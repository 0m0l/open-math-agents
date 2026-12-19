import Mathlib

/-!
# A191996: Numerators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191996
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a191996

/-- The Hardy--Littlewood twin-prime constant
`2 * product_{p > 2} (1 - 1 / (p - 1)^2)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes,
    if (p : ℕ) = 2 then 1
    else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The number of primes `p <= x` for which `p + 2` is also prime. -/
noncomputable def twinPrimeCount (x : ℝ) : ℕ :=
  {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime ∧ (p + 2).Prime}.ncard

/-- The Hardy--Littlewood conjecture for the pair of linear polynomials `x` and `x + 2`:
the twin-prime counting function is asymptotic to
`2 * C_2 * x / (log x)^2`, where `C_2` is the twin-prime constant. -/
def hardyLittlewoodTwinPrimeConjecture : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun x : ℝ => (twinPrimeCount x : ℝ))
    (fun x : ℝ => 2 * twinPrimeConstant * x / (Real.log x) ^ 2)

theorem main : hardyLittlewoodTwinPrimeConjecture := by
  sorry

end OMA.S_oeis_a191996

