import OMAReductions.R_oeis_a186254_R1
import Mathlib

/-!
# Step `oeis-a186254.R1.H1.R1`: split off the least admissible `m = 1`

`H1` of that reduction asserts eventual primality of a linear expression:

    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m * n + m - 1).Prime

The hypothesis `1 ≤ m` is a legible **non-strict** lower bound, so its least element is **`1`**. The split is by `m = 1` versus `m ≠ 1`.

**A peel on an outer variable leaves an inner `∃` intact.** The conclusion is `∃ K, ∀ n, …` — an existential at the head — which per round 729 blocks a **structural** split.
But `m` is bound by the *outer* `∀ m`, outside the `∃ K`, so restricting `m` leaves the existential untouched in both branches.

> Round 936 established that `∃` at the conclusion's head blocks a structural split but not a parameter split. This round shows the same for a **nested** quantifier structure: the peel happens at the outer binder, and everything inside it is carried along unchanged.

**The variable hierarchy has three levels:**

| level | binder | role |
|---|---|---|
| outermost | `∀ m` | **split variable** |
| middle | `∃ K` | threshold, depends on `m` |
| innermost | `∀ n` | index beyond `K` |

So `K` is a function of `m` — and after splitting at `m = 1`, the branch asserts there *exists* a threshold `K` for that specific `m`. Different `m` may need different `K`, which is why the
existential sits inside the `m`-quantifier rather than outside.

**`(m * n + m - 1)`** — parses as `((m * n) + m) - 1`, a three-term sum ending in a truncated subtraction. With `m ≥ 1` and `n ≥ 1` the value is `≥ 1`, so no truncation; and at the
boundary `m = 1` the expression is `n + 1 - 1 = n`.

**`u m n = 0`** is a hypothesis stating the sequence vanishes; the conclusion then claims primality of the linear form. So the statement says: **beyond some `K`, every `n` with `u m n = 0`
gives a prime.** Two hypotheses inside, one of them a filter on `n`.

**`(m * n + m - 1).Prime`** — dot notation on a parenthesised expression, so the primality predicate applies to the whole linear form.

Both branches: the first is the `m = 1` case with its own `K`, the second covers all `m ≥ 2`.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a186254_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a186254.R1.H1.R1 of step oeis-a186254.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a186254_R1_H1_R1

open OMA.S_oeis_a186254

/-- The least admissible `m = 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m = 1 → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m * n + m - 1).Prime

/-- The remaining range `m ≠ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m * n + m - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H1 := by
  intro h1 h2 m hm1
  by_cases h : m = 1
  · exact h1 m hm1 h
  · exact h2 m hm1 h

end OMA.R_oeis_a186254_R1_H1_R1
