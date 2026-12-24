import OMAReductions.R_mo_332147_R1_H2_R1
import Mathlib

/-!
# Step `mo-332147.R1.H2.R1.H1.R1`: split off the boundary value `n = 7`

`H1` of that reduction asserts, for every `n > 6`, the existence of a prime in the upper half of `(n, 2n)` at which
the Jacobi symbol of `-n` is `-1`:

    ∀ n, 6 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2n ∧ jacobiSym (-n) p = -1

The hypothesis `6 < n` makes `7` the smallest admissible value, so the split is by `n = 7` versus `7 < n`:

* `H1` — `n = 7`: the prime must lie in `(7, 14)` and satisfy a fixed Jacobi condition. This is a **single finite
  search** over a handful of candidates, with all quantities concrete; no uniformity in `n` is required.
* `H2` — `7 < n`: the general case, where the existence must be argued for an arbitrary `n ≥ 8` — and this is where
  the estimate on primes in `(n, 2n)` together with the equidistribution of Jacobi symbols `-1` can be used.

The branches are exhaustive and decidable. `n = 7` is genuinely the boundary of the admissible set: it is the case
a uniform-in-`n` argument does not need to cover, and isolating it lets the general branch assume `n ≥ 8` (so `2n`
and `n` are both large enough for the interval to contain several primes). `main` supplies the case by `by_cases`.
-/

-- Reduction mo-332147.R1.H2.R1.H1.R1 of step mo-332147.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_332147_R1_H2_R1_H1_R1

/-- The boundary value `n = 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n = 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

/-- The general case `7 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → n ≠ 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

theorem main : H1 → H2 → OMA.R_mo_332147_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 7
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_mo_332147_R1_H2_R1_H1_R1
