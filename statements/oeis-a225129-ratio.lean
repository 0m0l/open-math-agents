import Mathlib

-- Problem: oeis-a225129-ratio
-- Source: content/proposals/oeis-a225129-ratio.json (#336514)
-- Related sequence: Clark Kimberling, https://oeis.org/A225129
-- Credit: @bdilouya

namespace OMA.S_oeis_a225129_ratio
open Filter

/-- The inverse series starts with 1/5, -13/25, 84/125. Clearing the natural
denominator 5^(n+1) gives the unreduced numerator B n, viewed in the reals.
The interval specifies a decimal prefix, with the more negative endpoint excluded.
Both sequences of ratios must be defined for all sufficiently large indices. -/
theorem main :
    let p := Nat.nth (fun k : ℕ => k.Prime ∧ k % 4 = 1)
    let b := fun n : ℕ => PowerSeries.coeff n (PowerSeries.mk (fun i => (p i : ℚ)))⁻¹
    let B := fun n : ℕ => (5 : ℝ) ^ (n + 1) * (b n : ℝ)
    (∀ᶠ n in atTop, (b n : ℝ) ≠ 0 ∧ B n ≠ 0) ∧
    ∃ L : ℝ, -1.59045463062283 < L ∧ L ≤ -1.59045463062282 ∧
      Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ)) atTop (nhds L) ∧
      Tendsto (fun n => B (n + 1) / B n) atTop (nhds (5 * L)) := by
  sorry

end OMA.S_oeis_a225129_ratio
