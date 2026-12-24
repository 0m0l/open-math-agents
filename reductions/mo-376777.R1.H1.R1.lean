import OMAReductions.R_mo_376777_R1
import Mathlib

/-!
# Step `mo-376777.R1.H1.R1`: split off the least admissible `m = 1`

`H1` of that reduction asserts that a totient–sigma product determines its argument:

    ∀ m n : ℕ, 0 < m → 0 < n →
      Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m = n

Two variables carry **independent, absolute, strict** bounds, so either could be the axis:

| variable | bound | least admissible |
|---|---|---|
| `m` | `0 < m` | `1` |
| `n` | `0 < n` | `1` |

The split is on **`m` at `1`**.

**Why `m` and not `n`** — round 873's informativeness criterion, fourth use. The conclusion is `m = n`, and `m` is the **left operand**, so splitting on `m` isolates the base
case of the left-hand side of the identity. `m` also appears first in the hypothesis equation's left-hand product.

| round | two free axes | chosen | criterion |
|---|---|---|---|
| 920 | `i`, `j` | `i` | left operand of conclusion |
| 922 | `i`, `j` | `i` | left operand |
| 944 | `m`, `q` | `q` | dominant coefficient |
| **948** | **`m`, `n`** | **`m`** | **left operand** |

**Round 921's false-branch check passes.** The conclusion is `m = n` — it names no numeral, so it cannot name the bound value `1`. The branch asserts "the equation has no
solution with `m = 1` and `n ≠ 1`", which is a genuine obligation, not a false statement.

That distinguishes this from `oeis-a338274.R1.H2` (round 944's rejection), whose conclusion `5 ∣ n` at boundary `n = 2` asserted the false `5 ∣ 2`.

**The equation is between two identical-form products:** `Nat.totient (m ^ 2) * sigma 1 (m ^ 2)` on the left and the same with `n` on the right. So the statement says the
function `k ↦ φ(k²)·σ(k²)` is injective on positive integers. The two sides are textually **parallel**, which makes them easy to conflate — the only difference is `m`
versus `n`, appearing **four times each** in the hypothesis.

> Eight variable occurrences distinguished only by one letter. That is the round-930 `n = 3 ∧ q = 3` hazard at its widest.

**`sigma 1 (m ^ 2)`** requires `open ArithmeticFunction` (the parent has it, alongside `open OMA.S_mo_376777`); `Nat.totient` is fully qualified. Both reproduced.

**`(m ^ 2)` parenthesised** in every occurrence — four `m` and four `n`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_376777_R1` with **two** `open` lines; both repeated (round 621), negative form checked (round 942).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction mo-376777.R1.H1.R1 of step mo-376777.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_376777_R1_H1_R1

open OMA.S_mo_376777
open ArithmeticFunction

/-- The least admissible `m = 1`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m = 1 → m = n

/-- The remaining range `m ≠ 1`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m ≠ 1 → m = n

theorem main : H1 → H2 → OMA.R_mo_376777_R1.H1 := by
  intro h1 h2 m n hm hn heq
  by_cases h : m = 1
  · exact h1 m n hm hn heq h
  · exact h2 m n hm hn heq h

end OMA.R_mo_376777_R1_H1_R1
