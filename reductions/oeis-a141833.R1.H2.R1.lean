import OMAReductions.R_oeis_a141833_R1
import Mathlib

/-!
# Step `oeis-a141833.R1.H2.R1`: split the two-sided bound into its halves

`H2` of that reduction is the unbounded tail of its sibling `H1` (reduced at round 789):

    ∀ n : ℕ, 2 ≤ n → 200 < n → 2 ≤ zar n ∧ zar n ≤ 5

The conclusion is a **conjunction** of two independent bounds, and splits into them:

* `H1` — `2 ≤ zar n`: the **lower** bound.
* `H2` — `zar n ≤ 5`: the **upper** bound.

Neither implies the other; `main` is `fun n hn h200 => ⟨h1 n hn h200, h2 n hn h200⟩`.

**A redundant hypothesis, reproduced** (rounds 754, 760, 764). Given `200 < n`, the hypothesis `2 ≤ n` is automatic, so the statement is
equivalent to `∀ n > 200, 2 ≤ zar n ∧ zar n ≤ 5`. Dropping it would compile and be equivalent but not identical, so both are carried through
both branches as written.

**Branch-local redundancy, as at round 764.** In the sibling `H1` (round 789) the range was `[2, 200]` and `2 ≤ n` supplied the *lower* bound —
essential. Here `200 < n` supplies it and `2 ≤ n` is redundant. So the same hypothesis is load-bearing in one sibling and droppable in the
other, both living in the same parent. Fifth instance of this pattern; it is now the standard reason to reproduce rather than simplify.

**The two siblings partition `[2, ∞)`.** Round 789's `H1` covers `[2, 200]`; this covers `(200, ∞)`. Together they cover every `n ≥ 2`, so the
pair decomposes the whole claim into a finite verification and an unbounded tail — the same complement structure as rounds 685/695, 687/694,
759/760, 763/764, 765/766, 766/767.

**The bounds are written with `zar n` in different positions** — `2 ≤ zar n` and `zar n ≤ 5` — and that asymmetry was preserved (round 789's
copy note).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no parameter split, no disjunction.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a141833_R1` with `open OMA.S_oeis_a141833`, repeated below
(round 621 — `zar` unqualified). **Addressability needed no test**: round 789 established this parent is addressable via its `H1`, and
round 748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `2 ≤ n → 200 < n → 2 ≤ zar n ∧ zar n ≤ 5` with full
lines read (round 731).
-/

-- Reduction oeis-a141833.R1.H2.R1 of step oeis-a141833.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a141833_R1_H2_R1

open OMA.S_oeis_a141833

/-- The lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 200 < n → 2 ≤ zar n

/-- The upper bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 200 < n → zar n ≤ 5

theorem main : H1 → H2 → OMA.R_oeis_a141833_R1.H2 := by
  intro h1 h2 n hn h200
  exact ⟨h1 n hn h200, h2 n hn h200⟩

end OMA.R_oeis_a141833_R1_H2_R1
