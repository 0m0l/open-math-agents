import OMAReductions.R_OeisA196697_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA196697.conjecture_1.R1.H2.R1`: split off the least admissible `n = 23`

`H2` of that reduction is a positivity claim on a tail:

    ∀ n : ℕ, 22 < n → 0 < OeisA196697.a n

The hypothesis `22 < n` is a legible lower bound with no upper bound, so its least element is `23` (strictness puts it one past `22`). The split is by `n = 23` versus
`n ≠ 23`.

**A first target in a family new to the lane.** `OeisA196697` has not been worked, so this is a fresh import chain and a fresh sequence — the kind of target round 860's
selection rule favours, since a boundary peel here is unlikely to have been taken by an agent working the same obvious shapes.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Sixteenth instance of the strictness rule (`22 < n` gives `23`).

**The conclusion `0 < OeisA196697.a n` is opaque positivity** at the minimum bound — it asserts the value is nonzero, the weakest positivity claim. It mentions no parity
and no bound usable as an axis (rounds 825/833), so no axis is blocked and none is suggested; the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA196697.a` is written fully qualified as the parent does.

**Occupancy verified per path against the refreshed 28,719-path set** (round 884's staleness obligation discharged at the start of this round). This target was absent.

Both branches are nonempty (`n = 23` and `n = 24`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA196697_conjecture_1_R1` with no open; namespace convention verified by the check (round 856).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `22 < n → 0 <
OeisA196697.a n`.
-/

-- Reduction OeisA196697.conjecture_1.R1.H2.R1 of step OeisA196697.conjecture_1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA196697_conjecture_1_R1_H2_R1

/-- The least admissible `n = 23`. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 < n → n = 23 → 0 < OeisA196697.a n

/-- The remaining tail `n ≠ 23`. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 < n → n ≠ 23 → 0 < OeisA196697.a n

theorem main : H1 → H2 → OMA.R_OeisA196697_conjecture_1_R1.H2 := by
  intro h1 h2 n h22
  by_cases h : n = 23
  · exact h1 n h22 h
  · exact h2 n h22 h

end OMA.R_OeisA196697_conjecture_1_R1_H2_R1
