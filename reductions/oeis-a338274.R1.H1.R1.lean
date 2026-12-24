import OMAReductions.R_oeis_a338274_R1
import Mathlib

/-!
# Step `oeis-a338274.R1.H1.R1`: split off the boundary index `n = 1353560`

`H1` of that reduction is the positivity of the sequence past index 1353559:

    ∀ n : ℕ, 1353559 < n → 0 < a n

The hypothesis `1353559 < n` makes `n = 1353560` the smallest admissible index, so the split is by `n = 1353560` versus
`1353560 < n`:

* `H1` — `n = 1353560`: the claim is the single strict inequality `0 < a 1353560` — one concrete fact about a specific value.
* `H2` — `1353560 < n`: the general range, where positivity must be argued for every admissible `n` — the substantive claim, and
  the one in which the recurrence governing `a` matters.

`n = 1353560` is the boundary of the admissible set, the one index a uniform-in-`n` argument need not cover. The conclusion is a
single inequality with no existential, so the glue is a plain `by_cases`.

**Round 696's check:** the conclusion predicate is `0 < a n`. Neither branch's hypotheses mention `a` at all (they are
`1353559 < n`, plus `n = 1353560` in `H1`) — the round-705 strongest case. No `P → P`.

Both branches are nonempty (`n = 1353560` and `n = 1353561`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a338274_R1`; its `open OMA.S_oeis_a338274` is repeated
below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness (round 509); no
existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `1353559 < n → 0 < a n` (rounds 668–669) — the seven-digit numeral was copied character by character; a
transposed digit would change the statement while still compiling.

**Availability from round 718's fresh lists** (27,618 merged / 340 open, rebuilt that round); addressability left to
`oma.sh check` (rounds 700, 716).

The large numeral is not incidental: a threshold of 1353559 suggests the statement was established by finite verification up to
some bound, so the `H1` branch is genuinely a one-off check rather than a degenerate case.
-/

-- Reduction oeis-a338274.R1.H1.R1 of step oeis-a338274.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a338274_R1_H1_R1

open OMA.S_oeis_a338274

/-- The boundary index `n = 1353560`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1353559 < n → n = 1353560 → 0 < a n

/-- The general range `1353560 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1353559 < n → n ≠ 1353560 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a338274_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1353560
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a338274_R1_H1_R1
