import OMAReductions.R_oeis_a400802_R1
import Mathlib

/-!
# Step `oeis-a400802.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction gives a formula in terms of the totient and a `5`-divisibility indicator:

    ∀ n : ℕ, 2 ≤ n → Even n → a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)

Two hypotheses restrict `n`:

| hypothesis | form | role |
|---|---|---|
| `2 ≤ n` | non-strict lower bound | floor at `2` |
| `Even n` | **parity filter** | keeps even indices |

**The filter does not advance the boundary**, because `2` is even: the floor value passes the filter, so the least admissible `n` is **`2`** with no adjustment. That is the
round-923 configuration (`IsPrimorial 1` admitted the floor) rather than round-882's (`Even 1` rejected it).

| round | floor | filter | boundary passes? | least |
|---|---|---|---|---|
| 882 | 1 | `Even` | **no** (1 is odd) | 2 |
| 923 | 1 | `IsPrimorial` | yes | 1 |
| **965** | **2** | **`Even`** | **yes** (2 is even) | **2** |

> The adjustment is zero whenever the floor happens to satisfy the filter — and whether it does is a fact about the floor's *value*, not about the filter's kind.

**The truncated subtraction `Nat.totient n - 1`** is safe at the boundary: `Nat.totient 2 = 1`, so the term is `1 - 1 = 0` and no saturation occurs. For `n ≥ 2` the totient is
`≥ 1`, so the subtraction never saturates in the admissible range.

**`(if 5 ∣ n then 1 else 0)`** — an `if`-expression producing `1` or `0` as a `ℕ`. At `n = 2` the condition `5 ∣ 2` is false, so the value is `0`. Note this is a **decidable
indicator**, not a `Prop`; it is added to the totient, so it must be a numeral.

> Round 875 had an `if` inside the *conclusion* whose branch was fixed by the boundary. Here the `if` is inside an *expression*, and the boundary fixes which branch applies — the
> same mechanism in a different position.

**At `n = 2` the formula reads `a 2 = 0`**, since `totient 2 - 1 + 0 = 0`. So the branch asserts a specific value of the sequence.

**The `1` in `- 1` and the `1` in `then 1`** are different numerals in different roles — the first is a subtrahend, the second an indicator value. Both reproduced; a swap would
compile and change the formula.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a400802_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a400802.R1.H1.R1 of step oeis-a400802.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a400802_R1_H1_R1

open OMA.S_oeis_a400802

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → n = 2 →
    a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)

/-- The remaining even indices `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → n ≠ 2 →
    a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)

theorem main : H1 → H2 → OMA.R_oeis_a400802_R1.H1 := by
  intro h1 h2 n hn2 hev
  by_cases h : n = 2
  · exact h1 n hn2 hev h
  · exact h2 n hn2 hev h

end OMA.R_oeis_a400802_R1_H1_R1
