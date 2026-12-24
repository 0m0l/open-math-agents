import OMAReductions.R_oeis_a069837_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a069837.R1.H2.R1.H2.R1`: split off the boundary value `n = 129`

`H2` of that reduction extends the finite existence claim to the range above `128`:

    ∀ n, 128 < n → ∃ p, p.Prime ∧ (digits 10 p).length = n ∧ ∀ d ∈ digits 10 p, d ∈ {2,3,5,7}

The hypothesis `128 < n` makes `129` the smallest admissible value, so the split is by `n = 129` versus `129 < n`:

* `H1` — `n = 129`: the prime must have exactly 129 decimal digits, all in `{2,3,5,7}`. This is a **single finite
  search**: the witness is one concrete number, and no uniformity in `n` is required.
* `H2` — `129 < n`: the general case, where a prime of prescribed digit length with digits restricted to a
  four-element alphabet must be produced for arbitrary `n`. This is the substantive existence claim.

The branches are exhaustive and decidable. The quantified witness `p` is bound by `n`, not a free constant of the
statement, so `main` needs no constant-combination — the glue is a plain case split (round 582's rule is respected).

Note the split is a boundary split, but a **one-sided** one: unlike the earlier finite-range halving (round 575,
which split `(100,128]` into two bounded halves), the upper branch here is unbounded, so only the single boundary
value can be peeled off.
-/

-- Reduction oeis-a069837.R1.H2.R1.H2.R1 of step oeis-a069837.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a069837_R1_H2_R1_H2_R1

/-- The boundary value `n = 129`. -/
def H1 : Prop :=
  ∀ n : ℕ, 128 < n → n = 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

/-- The general case `129 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 128 < n → n ≠ 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

theorem main : H1 → H2 → OMA.R_oeis_a069837_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 129
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a069837_R1_H2_R1_H2_R1
