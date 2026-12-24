import OMAReductions.R_oeis_a365861_R1
import Mathlib

/-!
# Step `oeis-a365861.R1.H2.R1`: split the set equality into its two inclusions

`H2` of that reduction identifies the image of the positive integers under `a` with the set of "semi" numbers:

    (a '' Set.Ici 1 = {k : ℕ | IsSemi k})

A set equality splits by `Set.Subset.antisymm` into the two inclusions:

* `H1` — `a '' Set.Ici 1 ⊆ {k | IsSemi k}`: the image of the positives lies inside the semi set.
* `H2` — `{k | IsSemi k} ⊆ a '' Set.Ici 1`: every semi number is `a n` for some `n ≥ 1`.

**Second set-equality split in the lane** (after round 954's `Set.range a = Set.Ici 1`), and the two are duals:

| round | left side | direction of the harder inclusion |
|---|---|---|
| 954 | `Set.range a` | `Set.Ici 1 ⊆ Set.range a` — **surjectivity** |
| **955** | **`a '' Set.Ici 1`** | **`{k \| IsSemi k} ⊆ a '' Set.Ici 1`** — **surjectivity onto the semi set** |

So both splits isolate a surjectivity claim as one branch and a containment claim as the other — the same structural decomposition applied to different sets.

**`a '' Set.Ici 1`** is the **image** of `Set.Ici 1` under `a`, written with the `''` notation. It differs from `Set.range a` precisely by the restriction to indices `≥ 1`: the
image of `{1, 2, 3, …}` rather than of all of `ℕ`. So `a 0`, if it exists and differs, is excluded.

> That is the same `n = 0` distinction that rounds 812/857/951/952 had to reason about from the other side — here it is encoded in the set, not in a hypothesis.

**`{k : ℕ | IsSemi k}`** is a set-builder with a named predicate; the bound variable is `k`, and the predicate appears nowhere else, so no copy hazard beyond the name.

**The whole equality is wrapped in outer parentheses** — reproduced.

**`main`** is `intro h1 h2; exact Set.Subset.antisymm h1 h2`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a365861_R1` with one `open`; repeated (round 621), negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a365861.R1.H2.R1 of step oeis-a365861.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a365861_R1_H2_R1

open OMA.S_oeis_a365861

/-- The image of the positives under `a` lies inside the semi set. -/
def H1 : Prop := a '' Set.Ici 1 ⊆ {k : ℕ | IsSemi k}

/-- Every semi number is the image of some index at least `1`. -/
def H2 : Prop := {k : ℕ | IsSemi k} ⊆ a '' Set.Ici 1

theorem main : H1 → H2 → OMA.R_oeis_a365861_R1.H2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a365861_R1_H2_R1
