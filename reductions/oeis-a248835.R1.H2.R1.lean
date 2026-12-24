import OMAReductions.R_oeis_a248835_R1
import Mathlib

/-!
# Step `oeis-a248835.R1.H2.R1`: split off the least admissible `n = 501`

`H2` of that reduction asserts a prime between `n` and `a n`:

    ∀ n : ℕ, 1 < n → 500 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

**Two lower bounds on the same variable, one redundant.** `500 < n` implies `1 < n`, so the first hypothesis is **logically redundant** — and it is reproduced anyway, because
redundancy is a property of the *branch* (rounds 754/760/796/821/833/835/837), not something to tidy away.

The tighter bound sets the floor: `500 < n` gives least admissible **`501`**. The split is by `n = 501` versus `n ≠ 501`.

| hypothesis | floor implied | binding? |
|---|---|---|
| `1 < n` | 2 | superseded |
| `500 < n` | **501** | **binding** |

So the rule "take the bound, advance past filter rejections" applies to the **tightest** bound; a weaker bound on the same variable contributes nothing to the minimum. That is
the first time the rule has been exercised with two bounds on one variable rather than one bound plus one filter.

**The `∃ p` is untouched by the split.** Both branches retain `∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n`, with only `n` restricted. Round 729's trap concerns splitting the
*existential* (which would require combining witnesses); a parameter peel on `n` leaves it intact.

> The presence of `∃` at the head of the conclusion blocks a *structural* split but not a *parameter* split. Those are different questions, and the head-position rule answers
> only the first.

**The three-way conjunction inside the `∃`** (`p.Prime ∧ n < p ∧ p < a n`) is the witness's property — not splittable here, and not a conclusion-head conjunction.

**`a n`** is the sequence applied to `n`; `p < a n` compares the witness prime to it. Both `n` and `p` appear in the comparison, with `p` bound by the existential.

**No numerals beyond the bounds** (`1`, `500`) — a light copy load after the recent dense targets.

**`open OMA.S_oeis_a248835`** repeated (round 621).

Both branches substantive: the `n = 501` case asserts a specific bound, and the remainder covers all larger `n`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a248835_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 28,944-path set. No `let`, no `∀ᶠ`; verbatim copy of the three-hypothesis chain.
-/

-- Reduction oeis-a248835.R1.H2.R1 of step oeis-a248835.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a248835_R1_H2_R1

open OMA.S_oeis_a248835

/-- The least admissible `n = 501` — set by the tighter of two bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 500 < n → n = 501 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

/-- The remaining range `n ≠ 501`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 500 < n → n ≠ 501 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

theorem main : H1 → H2 → OMA.R_oeis_a248835_R1.H2 := by
  intro h1 h2 n h1n h500
  by_cases h : n = 501
  · exact h1 n h1n h500 h
  · exact h2 n h1n h500 h

end OMA.R_oeis_a248835_R1_H2_R1
