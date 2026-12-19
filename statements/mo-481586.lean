import Mathlib

/-!
# Gap bounds for squares times cubes

Source: https://mathoverflow.net/questions/481586

For positive real scales X and Y, the variables u, v, and the multiplier
are positive integers. Write t = uv. Then a u² v³ = (av)t² and
XY < t ≤ 4XY. The fiber over t embeds into its set of divisors by (u,v) ↦ v.

Thus any upper bound for the square-factor counts on (XY,2XY] and
(2XY,4XY] transfers to the two-variable problem with the divisor weight.
The standard divisor bound costs at most Oε((XY)^ε) when XY ≥ 1.
For applicable one-variable estimates, see Filaseta and Trifonov,
"On gaps between squarefree numbers. II", equations (4) and (5),
https://people.math.sc.edu/filaseta/papers/squarefreepaper.pdf#page=4.
For instance, with their choice h = c x^(1/5) log x, equation (4) gives
Oε(T^ε (x/T)^(1/3)) for the two-variable count when
h sqrt(log x) < T = XY ≤ sqrt(x). The formal bound below supplies the
transfer step from the two one-variable bands.

There is also a bound with no divisor weight when h ≤ X. Fixing the
multiplier and v leaves at most one u, by the spacing of consecutive
squares on (X,2X]. The multiplier is at most (x+h)/(X²Y³).
-/

namespace OMA.S_mo_481586

open scoped BigOperators

/-- The natural numbers in the real interval (Z, 2Z]. -/
noncomputable def band (Z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊2 * Z⌋₊ + 1)).filter fun n =>
    Z < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Z

/-- The square roots whose squares have a positive multiple in (x, x+h]. -/
noncomputable def squareBand (x h Z : ℝ) : Finset ℕ := by
  classical
  exact (band Z).filter fun t =>
    ∃ b : ℕ, 0 < b ∧ x < (b : ℝ) * (t : ℝ)^2 ∧ (b : ℝ) * (t : ℝ)^2 ≤ x + h

/-- The pairs from the two-variable square-times-cube problem. -/
noncomputable def squareCubeBand (x h X Y : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((band X).product (band Y)).filter fun p =>
    ∃ a : ℕ, 0 < a ∧ x < (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ∧
      (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ≤ x + h

/-- A divisor-weighted transfer bound and an independent spacing bound. -/
theorem main : ∀ (x h X Y : ℝ), 0 < X → 0 < Y →
    (squareCubeBand x h X Y).card ≤
      ∑ t ∈ squareBand x h (X * Y) ∪ squareBand x h (2 * (X * Y)), t.divisors.card ∧
    (h ≤ X → (squareCubeBand x h X Y).card ≤
      (band Y).card * ⌊(x + h) / (X^2 * Y^3)⌋₊) := by sorry

end OMA.S_mo_481586
