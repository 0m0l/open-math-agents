import OMAReductions.R_oeis_a380414_R1
import Mathlib

/-!
# Step `oeis-a380414.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction restricts the sequence's values to a five-element set:

    ∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)

The hypothesis `1 ≤ n` is a **legible lower bound with no upper bound**, so its least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**Round 830's legibility rule**: legible lower bound → split at the bound, even though the other branch is then the entire infinite tail. The
discriminator is legibility, not boundedness — here the bound names its least element exactly, so `1` is the distinguished value and an interior cut
would be strictly worse.

**The conclusion is a membership in an explicit five-element Finset.** That matters for which split kinds are available:

* the membership's `∧`-free content is not a conjunction, so no conjunction split;
* the set is a `Finset` literal, not a set-builder with a predicate, so no definitional unfolding;
* it is not a biconditional or a unique-existence claim.

So the parameter split is the only available decomposition — and here it is enough, because `n` ranges over an infinite set with a legible start.

**The literal `{1, 2, 4, 6, 8}` must be reproduced exactly.** Five numerals with a gap at `3`, `5`, and `7` — the set is the powers of two up to `8` plus
`6`, which is not a pattern the eye completes reliably. A transposed or omitted digit compiles and states a different restriction; this is the
invisible-error class of rounds 760/763/770/788/791/794, and the literals there were ascending runs whereas this one has gaps.

**The `Finset ℕ` ascription is part of the statement.** The literal carries an explicit type ascription inside parentheses, and the membership is
`a n ∈ (… : Finset ℕ)`. Reproduced as written.

**Round 825's conclusion test:** the conclusion `a n ∈ {1,2,4,6,8}` mentions no parity, no primality, no bound usable as a split condition — no axis
blocked, none suggested.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle the membership.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct; the decomposition splits inside it. Parent
declares `namespace OMA.R_oeis_a380414_R1` with `open OMA.S_oeis_a380414`, repeated below (round 621 — `a` unqualified). **Addressability needed no
test**: round 831 established this parent is addressable via its `H2`, and round 748's per-parent rule classifies `H1` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ n → a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)` with full lines
read (round 731).
-/

-- Reduction oeis-a380414.R1.H1.R1 of step oeis-a380414.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a380414_R1_H1_R1

open OMA.S_oeis_a380414

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a380414_R1.H1 := by
  intro h1 h2 n h1n
  by_cases h : n = 1
  · exact h1 n h1n h
  · exact h2 n h1n h

end OMA.R_oeis_a380414_R1_H1_R1
