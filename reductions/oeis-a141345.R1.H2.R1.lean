import OMAReductions.R_oeis_a141345_R1
import Mathlib

/-!
# Step `oeis-a141345.R1.H2.R1`: split off the least admissible `p = 5`

`H2` of that reduction asserts every prime above `3` is a prime distance between highly composite numbers:

    ∀ p : ℕ, p.Prime → 3 < p → ∃ n : ℕ, IsHighlyComposite n ∧ primeDistance n = p

Two hypotheses restrict `p`:

| hypothesis | form | role |
|---|---|---|
| `3 < p` | strict lower bound | floor at `4` |
| `p.Prime` | **filter** | keeps primes only |

**The filter advances by one**, because `4` is not prime: least admissible `p` is **`5`**.

**Third instance of exactly this computation**, across three families:

| round | statement shape | bound | filter | least |
|---|---|---|---|---|
| 911 | `p.Prime → 3 < p → IsGreatest …` | `3 < p` | `p.Prime` | **5** |
| 984 | `3 < n → n.Prime → gcd … = …` | `3 < n` | `n.Prime` | **5** |
| **987** | **`p.Prime → 3 < p → ∃ n, …`** | **`3 < p`** | **`p.Prime`** | **5** |

Three confirmations with the hypotheses in **two different orders** (911 has `p.Prime` first, 984 and 987 have the bound first or filter first variously) — and the least element is `5`
regardless. So the hypothesis *order* does not affect the admissible-set computation; only the (floor, filter) pair does.

> That is worth stating because order matters for copying and not at all for mathematics. The two concerns are independent.

**The `∃ n` is at the conclusion's head**, which blocks a structural split (round 729) but not a parameter peel on `p`, since `p` is bound outside it (round 963's nesting
criterion).

**`IsHighlyComposite n ∧ primeDistance n = p`** — the witness property, a two-fold conjunction with the equation last. Note `p` (the split variable) appears inside the
witness's equation, so restricting `p` changes what is being witnessed.

**Round 921's check passes by absence** — the conclusion names no numeral outside the existential (round 962's class).

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `p = 5` — parameter peel, genuine decomposition. And the `p ≠ 5` branch retains the
`p.Prime` filter, so it ranges over primes `≥ 7`.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a141345_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a141345.R1.H2.R1 of step oeis-a141345.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a141345_R1_H2_R1

open OMA.S_oeis_a141345

/-- The least admissible `p = 5` — `4` is rejected by the prime filter. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p = 5 → ∃ n : ℕ, IsHighlyComposite n ∧ primeDistance n = p

/-- The remaining primes `p ≠ 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≠ 5 → ∃ n : ℕ, IsHighlyComposite n ∧ primeDistance n = p

theorem main : H1 → H2 → OMA.R_oeis_a141345_R1.H2 := by
  intro h1 h2 p hp h3
  by_cases h : p = 5
  · exact h1 p hp h3 h
  · exact h2 p hp h3 h

end OMA.R_oeis_a141345_R1_H2_R1
