import OMAReductions.R_OeisA253187_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA253187…conjecture_1.R1.H2.R1`: split off the least admissible `n = 151`

`H2` of that reduction is the unbounded tail of its sibling `H1` (reduced at round 857):

    ∀ n : ℕ, 150 < n → 0 < OeisA253187.a n

The hypothesis `150 < n` is a legible lower bound with no upper bound, so its least element is `151`. The split is by `n = 151` versus `n ≠ 151`.

**The two siblings partition `ℕ` at `150`.** Round 857's `H1` covers `[0, 150]` — a finite range with no lower bound, whose least element is `0`. This
covers `(150, ∞)`, whose least element is `151`. So the pair partitions `ℕ` exactly, with the cut written as `150 < n` / `n ≤ 150`.

| | round 857 (`H1`) | round 858 (`H2`) |
|---|---|---|
| range | `[0, 150]` | `(150, ∞)` |
| least admissible | `0` | `151` |

**Note the boundary values differ by more than one** — `0` and `151` — because the two halves of the partition have different *shapes*: a finite range
starting at zero, and a half-line starting just past the cut. A reader expecting sibling boundaries to be adjacent (as in rounds 762/763, 789/790) would
be surprised; the complementarity is in the ranges, not in the boundary values.

**Fifteenth instance of the strictness rule**: `150 < n` gives `151`.

**The conclusion `0 < a n` is opaque positivity**, mentioning no parity or bound usable as an axis — no axis blocked, none suggested.

Both branches are nonempty (`n = 151` and `n = 152`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA253187_conjecture_1_R1` with **no `open` line** (verified by grep, round 621), so
`OeisA253187.a` is written fully qualified. **Addressability needed no test**: round 857 established this parent is addressable via its `H1`, and round
748's per-parent rule classifies `H2` as well. **Target namespace convention verified by running the check** (round 856's lint lesson) rather than by
analogy. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `150 < n → 0 < OeisA253187.a n`.
-/

-- Reduction OeisA253187.conjecture_1.R1.H2.R1 of step OeisA253187.conjecture_1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R1_H2_R1

/-- The least admissible `n = 151`. -/
def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n = 151 → 0 < OeisA253187.a n

/-- The remaining tail `n ≠ 151`. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≠ 151 → 0 < OeisA253187.a n

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R1.H2 := by
  intro h1 h2 n h150
  by_cases h : n = 151
  · exact h1 n h150 h
  · exact h2 n h150 h

end OMA.R_OeisA253187_conjecture_1_R1_H2_R1
