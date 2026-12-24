import OMAReductions.R_oeis_a154404_R1
import Mathlib

/-!
# Step `oeis-a154404.R1.H2.R1`: split off the boundary `n = 201`

`H2` of that reduction is the unbounded positivity tail:

    ∀ n : ℕ, 200 < n → 4 < n → 0 < a n

The hypothesis `200 < n` makes `n = 201` the smallest admissible index, so the split is by `n = 201` versus `201 < n`:

* `H1` — `n = 201`: the claim is the single strict inequality `0 < a 201` — one concrete fact about a specific value, at the left
  endpoint of the tail.
* `H2` — `201 < n`: the remaining tail, where positivity must hold for every admissible `n` — the substantive claim.

**The second hypothesis is redundant, and that is worth recording.** Given `200 < n` we have `4 < n` automatically, so the statement
is equivalent to `∀ n > 200, 0 < a n`. Splitting on `n = 201` is therefore unaffected by the redundancy — both branches inherit both
hypotheses unchanged — but it is worth noting because a redundancy in the hypothesis list is exactly the sort of thing that can make a
`P → P` check misfire: the conclusion `0 < a n` is unrelated to either hypothesis, so there is no risk here, but the general point is
that redundant hypotheses should be *identified* rather than relied on being harmless.

**The boundary is the range bound's successor.** Unlike the admissible-set splits of rounds 684–753, there is no restrictive predicate
here to intersect with `200 < n` — the second hypothesis is implied by the first, not independent of it — so the least admissible
value is simply `201`. That is the plain boundary peel (rounds 674, 682, 688, 691), appropriate when no legible restrictive condition
is present.

**Round 696/721 check:** the conclusion predicate is `0 < a n`. Neither branch's hypotheses mention `a` (they are the two bounds and
`n = 201`). No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 201` and `n = 202`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a154404_R1`; its `open OMA.S_oeis_a154404` is repeated below
(round 621 — `a` is used unqualified). **Addressability needed no test**: round 753 established this parent is addressable by
submitting its `H1`, and round 748's per-parent rule says that classifies `H2` as well. The build is the confirmation.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `200 < n → 4 < n → 0 < a n` with full lines read (round 731) — the redundant hypothesis `4 < n` is **included**
exactly as the parent states it, since dropping it would change the statement even though it is logically implied.

That last point is the round's main discipline: a redundant hypothesis must be reproduced, not simplified. Removing it would produce a
statement that is *equivalent* but not *identical*, and this lane's contract is to mirror the parent verbatim.
-/

-- Reduction oeis-a154404.R1.H2.R1 of step oeis-a154404.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a154404_R1_H2_R1

open OMA.S_oeis_a154404

/-- The boundary index `n = 201`. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → 4 < n → n = 201 → 0 < a n

/-- The remaining tail `n ≠ 201`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 4 < n → n ≠ 201 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a154404_R1.H2 := by
  intro h1 h2 n h200 h4
  by_cases h : n = 201
  · exact h1 n h200 h4 h
  · exact h2 n h200 h4 h

end OMA.R_oeis_a154404_R1_H2_R1
