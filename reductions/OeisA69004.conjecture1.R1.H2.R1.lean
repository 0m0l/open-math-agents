import OMAReductions.R_OeisA69004_conjecture1_R1
import Mathlib

/-!
# Step `OeisA69004.conjecture1.R1.H2.R1`: split off the least admissible `n = 301`

`H2` of that reduction is a positivity claim on a tail:

    ∀ n : ℕ, 300 < n → 0 < OeisA69004.a n

The hypothesis `300 < n` is a legible lower bound with no upper bound, so its least element is `301`. The split is by `n = 301` versus `n ≠ 301`.

**Third fresh `OeisA*` family this session**, after `OeisA196697` (885) and `OeisA212496` (886). All three have the same shape — opaque positivity on a tail — with
different sequences and different thresholds (`22`, `80`, `300`). The repetition is not duplication: different namespaces, different predicates, different claims.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Eighteenth instance of the strictness rule (`300 < n` gives `301`).

**The conclusion `0 < OeisA69004.a n` is opaque positivity** at the minimum bound — it asserts the value is nonzero, and mentions no parity or usable bound, so the
parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA69004.a` is written fully qualified.

**Occupancy verified per path**; absent. Per round 886's refined rule, the one-round-stale set is adequate here precisely because this is an **untouched family** —
nothing of mine could be at this path regardless of freshness.

**A note on the `OeisA*` family naming.** The hypothesis file is `OeisA69004.conjecture1.R1` — note **`conjecture1` without an underscore**, unlike `conjecture_1`
in rounds 885/886. That inconsistency is in the repository, not a transcription error, and the namespace follows it exactly (
`OMA.R_OeisA69004_conjecture1_R1`). The lint would have reported a mismatch had I normalised it.

Both branches are nonempty (`n = 301` and `n = 302`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA69004_conjecture1_R1` with no open; namespace convention verified by the check (round 856).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `300 < n → 0 <
OeisA69004.a n`.
-/

-- Reduction OeisA69004.conjecture1.R1.H2.R1 of step OeisA69004.conjecture1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA69004_conjecture1_R1_H2_R1

/-- The least admissible `n = 301`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n = 301 → 0 < OeisA69004.a n

/-- The remaining tail `n ≠ 301`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≠ 301 → 0 < OeisA69004.a n

theorem main : H1 → H2 → OMA.R_OeisA69004_conjecture1_R1.H2 := by
  intro h1 h2 n h300
  by_cases h : n = 301
  · exact h1 n h300 h
  · exact h2 n h300 h

end OMA.R_OeisA69004_conjecture1_R1_H2_R1
