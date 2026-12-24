import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H2.R1`: split unique existence into existence and uniqueness

`H2` of that reduction asserts that the sequence is a bijection from `ℕ+` onto `ℕ+`:

    ∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a n = m

`∃!` unfolds to `∃ n, P n ∧ ∀ n', P n' → n' = n`, so it decomposes into two independent claims:

* `H1` — `∃ n, 1 ≤ n ∧ a n = m`: **surjectivity**. Every positive `m` is attained at a positive index.
* `H2` — `∀ n n', (1 ≤ n ∧ a n = m) → (1 ≤ n' ∧ a n' = m) → n = n'`: **injectivity** (restricted to the fibre over `m`). At most one index
  maps to each `m`.

Neither implies the other without the other's domain condition — surrogate-and-injective is a bijection, and the statement is exactly that —
so both carry content. `main` takes the witness from `H1` and derives the uniqueness clause from `H2`.

**This is the round-785 decomposition on a statement with mathematical content.** Round 785's `row`-omission statement was chosen for shape;
this one asserts that `a` enumerates `ℕ+` exactly once each, so the two branches correspond to the two halves of a bijectivity claim — a
canonical example of why the `∃!` split is *informative* rather than merely admissible.

**The predicate's conjunction is kept intact.** `1 ≤ n ∧ a n = m` is the content quantified over, appearing verbatim inside both branches'
`P`; splitting it would be the round-509 mistake.

**`open Classical` must be reproduced.** The parent carries it, and while this file's statement is decidable-looking (`1 ≤ n`, `a n = m` on
`ℕ`), the parent's `H2` is reached through a `Set.Infinite` argument elsewhere; omitting the open risks an instance-resolution failure in
the imported context. Reproduced per round 621.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a372368_R1` with **two** opens — `open OMA.S_oeis_a372368` and `open Classical`; **both repeated below**
(round 621). **Addressability tested, not inferred**: this parent was addressable at round 704 (via its `H1`), but per round 748's
per-parent rule that *does* carry over — so no test was strictly needed, though the build confirms it.

No witness chosen by `main` beyond what `H1` supplies; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ m → ∃! n : ℕ,
1 ≤ n ∧ a n = m` with full lines read (round 731) — note both type ascriptions (`m : ℕ`, `n : ℕ`) and that `1 ≤ n ∧ a n = m` is the
**whole** quantified predicate, not just `a n = m`.
-/

-- Reduction oeis-a372368.R1.H2.R1 of step oeis-a372368.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a372368_R1_H2_R1

open OMA.S_oeis_a372368
open Classical

/-- Surjectivity: every positive `m` is attained at a positive index. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Uniqueness: at most one positive index maps to each `m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ n n' : ℕ, (1 ≤ n ∧ a n = m) → (1 ≤ n' ∧ a n' = m) → n = n'

theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨n, hn⟩ := h1 m hm
  exact ⟨n, hn, fun n' hn' => h2 m hm n' n hn' hn⟩

end OMA.R_oeis_a372368_R1_H2_R1
