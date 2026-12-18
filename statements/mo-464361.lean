import Mathlib

/-!
# Excess reciprocal-gap energy of the primes

Source: https://mathoverflow.net/questions/464361
Credit: @shingokmg

Each unordered pair of distinct primes up to x contributes the reciprocal
of its gap. The final paragraph of the source suggests an additive excess
over x/log(x) on the scale sqrt(x)/log(x). We state that proposed order
as two positive constant bounds holding for all sufficiently large real x.
-/

namespace OMA.S_mo_464361

open Filter

noncomputable def energy (x : ℝ) : ℝ :=
  let ps := (Finset.range (Nat.floor x + 1)).filter Nat.Prime
  ∑ p ∈ ps, ∑ q ∈ ps.filter (· < p), 1 / ((p : ℝ) - (q : ℝ))

theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop,
      c * (Real.sqrt x / Real.log x) ≤ energy x - x / Real.log x ∧
        energy x - x / Real.log x ≤ C * (Real.sqrt x / Real.log x) := by
  sorry

end OMA.S_mo_464361
