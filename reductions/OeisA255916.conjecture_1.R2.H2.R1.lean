import OMAReductions.R_OeisA255916_conjecture_1_R2
import Mathlib

/-!
# Step `OeisA255916…conjecture_1.R2.H2.R1`: cut the unbounded tail at `n = 400`

`H2` of that reduction is the unbounded positivity tail of its sibling `H1` (reduced at round 812):

    ∀ n : ℕ, 40 < n → 0 < OeisA255916.a n

The sequence is opaque — no definition is visible in the statement — so no admissible-set computation is available and the range peel is the
only option (round 686's illegibility case). The split cuts `(40, ∞)` into `(40, 400]` and `(400, ∞)`:

* `H1` — `40 < n ∧ n ≤ 400`: a **finite** range of 360 values.
* `H2` — `400 < n`: the far tail.

**Why `400` and not `41`.** Round 769's criterion: for an opaque unbounded statement, choose the cut that makes one branch **finite**. Cutting
at `41` would give a single point and leave the whole unbounded obligation intact — a cut at the hypothesis's own boundary that changes no
structure. Ten times the bound (`400`) is a convention, not a derivation, and that arbitrariness is honest: with an opaque sequence there is no
distinguished interior value to find.

**The two siblings partition `ℕ`.** Round 812's `H1` covers `[0, 40]`; this covers `(40, ∞)`. Together they cover every `n`, so the pair
decomposes the whole positivity claim into a finite verification and an unbounded tail — the complement structure of rounds 685/695, 759/760,
763/764, 765/766, 789/790 and others.

**The only hypothesis is `40 < n`**, so unlike round 812's `H1` there is no redundant hypothesis to reproduce and no bound-order choice to make
(rounds 753, 758, 764, 812). The plain peel is the only available shape.

**This is an interior range peel — the weakest kind in the taxonomy** (rounds 704, 752, 768, 769, 809). It is sound and it is the correct
fallback, but it marks nothing about the statement: the two branches are the same claim at different ranges. Worth recording that this is the
second consecutive interior peel, and that such runs are low-value even when every file compiles.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both branches are nonempty as ranges (`n = 41` and `n = 401`), so the split is sound regardless of the sequence's behaviour; an unsatisfiable
premise would be acceptable per round 747.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA255916_conjecture_1_R2` with **no `open` line** (verified by grep,
round 621), so `OeisA255916.a` is written fully qualified. **Addressability needed no test**: round 812 established this parent is addressable
via its `H1`, and round 748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `40 < n → 0 < OeisA255916.a n` with full lines read
(round 731).
-/

-- Reduction OeisA255916.conjecture_1.R2.H2.R1 of step OeisA255916.conjecture_1.R2.H2
-- Credit: @thread3d

namespace OMA.R_OeisA255916_conjecture_1_R2_H2_R1

/-- The finite portion of the tail, `(40, 400]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n ≤ 400 → 0 < OeisA255916.a n

/-- The far tail, `(400, ∞)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 0 < OeisA255916.a n

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R2.H2 := by
  intro h1 h2 n h40
  by_cases h : n ≤ 400
  · exact h1 n h40 h
  · exact h2 n (not_le.mp h)

end OMA.R_OeisA255916_conjecture_1_R2_H2_R1
