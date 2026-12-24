import OMAReductions.R_oeis_a352568_R1
import Mathlib

/-!
# Step `oeis-a352568.R1.H2.R1`: split the biconditional into its two directions

`H2` of that reduction equates two conditions on a multiset of parts:

    ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n - 1 →
      (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
      (realizable n L ↔ divisorCondition n L)

The conclusion is a **biconditional** under four hypotheses (`8 < n`, the cardinality equation, and the pointwise bound), and splits into
its two directions:

* `H1` — `realizable n L → divisorCondition n L`: the **forward** direction. A realization yields a divisibility condition — from a
  combinatorial/constructive property to an arithmetic one.
* `H2` — `divisorCondition n L → realizable n L`: the **backward** direction — from an arithmetic condition to a construction. This is the
  direction that must *produce* something, and is normally the harder half.

Neither implies the other; `main` is `fun n hn L hcard hb => ⟨h1 n hn L hcard hb, h2 n hn L hcard hb⟩`.

**Round 778's precondition satisfied.** The `↔` sits at the top of the conclusion after all four hypotheses; no existential scopes over it,
so the branches share no witness. The hypotheses are *introduced before* the biconditional in each branch, which is the round-777 form
(`∀ n, h n → (P n ↔ Q n)`) rather than the bare `∀ S, P S ↔ Q S`.

**All four hypotheses must be repeated in both branches.** The split is on the connective, so each branch is `… → (one direction)`. Dropping
any hypothesis — particularly the pointwise bound `∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2` — would weaken the branch and make `main` unprovable,
which is the round-754/760 reproducibility point applied to a four-hypothesis statement.

**Two subterms easy to mistype.** `L.card = n - 1` uses `ℕ`-truncated subtraction on the *right* (the cardinality is on the left); and
`s ≤ n / 2` is natural division, not a rational half — `n / 2` truncates, so for odd `n` the bound is `⌊n/2⌋`. Both reproduced from the
parent's full line (round 731).

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable, no disjunction split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's `open OMA.S_oeis_a352568` appears **before** the `namespace` declaration in the file; it is
repeated below inside the namespace, which is where it takes effect for this file (round 621). **Addressability tested, not inferred**: a
new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a352568.R1.H2.R1 of step oeis-a352568.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a352568_R1_H2_R1

open OMA.S_oeis_a352568

/-- The forward direction: a realization yields the divisor condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n - 1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
    realizable n L → divisorCondition n L

/-- The backward direction: the divisor condition yields a realization. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n - 1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
    divisorCondition n L → realizable n L

theorem main : H1 → H2 → OMA.R_oeis_a352568_R1.H2 := by
  intro h1 h2 n hn L hcard hb
  exact ⟨h1 n hn L hcard hb, h2 n hn L hcard hb⟩

end OMA.R_oeis_a352568_R1_H2_R1
