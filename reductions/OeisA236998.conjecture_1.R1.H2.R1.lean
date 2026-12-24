import OMAReductions.R_OeisA236998_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA236998.conjecture_1.R1.H2.R1`: split off the least admissible `n = 101`

`H2` of that reduction is a positivity claim on a tail:

    ∀ n : ℕ, 100 < n → 0 < OeisA236998.a n

The hypothesis `100 < n` is a legible lower bound with no upper bound, so its least element is `101`. The split is by `n = 101` versus `n ≠ 101`.

**Fourth fresh `OeisA*` family this session** — `OeisA196697` (22), `OeisA212496` (80), `OeisA69004` (300), `OeisA236998` (100). Four different sequences, four
different thresholds, one shape. The thresholds span 22–300, so the family-specific constants are genuinely varied rather than templated.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Nineteenth instance of the strictness rule (`100 < n` gives `101`).

**A threshold of exactly `100`** is a mild copy hazard: `100 < n` could be mis-transcribed as `n < 100`, which reverses the tail to a bounded range and compiles. Round
869's check (are the conclusion's named values inside the admissible set?) does not apply here because the conclusion names no value, but the direction of a round-number
inequality is easy to flip by habit — the previous three thresholds (`22`, `80`, `300`) were all in the same direction, which makes the pattern feel settled.

**The conclusion `0 < OeisA236998.a n` is opaque positivity** at the minimum bound, mentioning no parity or usable bound, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA236998.a` is written fully qualified.

**Occupancy verified per path**; absent. Per round 886's rule the one-round-stale set suffices for an untouched family.

Both branches are nonempty (`n = 101` and `n = 102`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA236998_conjecture_1_R1` (with the underscore form `conjecture_1`, unlike round 887's
`conjecture1`) — reproduced as found rather than regularised. Namespace convention verified by the check (round 856). **Addressability tested, not inferred**: a new
parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `100 < n → 0 < OeisA236998.a n`.
-/

-- Reduction OeisA236998.conjecture_1.R1.H2.R1 of step OeisA236998.conjecture_1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA236998_conjecture_1_R1_H2_R1

/-- The least admissible `n = 101`. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n = 101 → 0 < OeisA236998.a n

/-- The remaining tail `n ≠ 101`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n ≠ 101 → 0 < OeisA236998.a n

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1.H2 := by
  intro h1 h2 n h100
  by_cases h : n = 101
  · exact h1 n h100 h
  · exact h2 n h100 h

end OMA.R_OeisA236998_conjecture_1_R1_H2_R1
