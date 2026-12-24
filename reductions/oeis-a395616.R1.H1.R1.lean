import OMAReductions.R_oeis_a395616_R1
import Mathlib

/-!
# Step `oeis-a395616.R1.H1.R1`: split off the initial index `n = 1`

`H1` of that reduction is the positivity of the OEIS sequence `a` at every positive index:

    ∀ n : ℕ, 1 ≤ n → 0 < a n

The split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: the **seed** of the sequence. Positivity here is a fact about the single value `a 1`, with no
  predecessor in range and so no induction hypothesis to use.
* `H2` — `1 < n`: every later index, where positivity must be propagated through the recurrence defining `a`.

`n = 1` is the boundary of `1 ≤ n` and, for a term-recursive sequence, the unique index without a predecessor inside the
range — so this separates the induction base from its step.

**Honest note on pattern repetition.** This is the third OEIS seed split in recent rounds (650 on `oeis-a387731`, 671 on
`oeis-a395412`, now here). The *content* differs each time — different sequence, different claimed property (`0 < a n`
versus `a n ≠ 0`) — so these are not duplicates in the round-614 sense. But the *shape* is repeated, and that is a sign the
OEIS families offer few axes: their statements quantify over `n ≥ 1` with no other parameter, leaving the range boundary as
almost the only decidable cut. Recorded so that a run of seed splits reads as a property of the source material rather than
as a rut in the method.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a395616_R1`; its `open OMA.S_oeis_a395616` is
repeated below (round 621); both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential
constant (round 582/594); no `let` (round 486).

**Free-target check (round 671's method):** absent from `upstream/main` **and** from the file list of all open PRs.
-/

-- Reduction oeis-a395616.R1.H1.R1 of step oeis-a395616.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a395616_R1_H1_R1

open OMA.S_oeis_a395616

/-- The initial index `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → 0 < a n

/-- The inductive step `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a395616_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a395616_R1_H1_R1
