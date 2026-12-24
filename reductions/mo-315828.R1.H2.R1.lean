import OMAReductions.R_mo_315828_R1
import Mathlib

/-!
# Step `mo-315828.R1.H2.R1`: cut the unbounded tail at `n = 100`

`H2` of that reduction is the unbounded tail of its sibling `H1` (reduced at round 826):

    ∀ n b e : ℕ, 30 < n → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

The split cuts `(30, ∞)` in `n` into `(30, 100]` and `(100, ∞)`:

* `H1` — `30 < n ∧ n ≤ 100`: a **finite** range of 70 values of `n`.
* `H2` — `100 < n`: the far tail.

**Why `100` and not `31`.** Round 769's criterion: for an unbounded statement choose the cut that makes one branch **finite**. Cutting at `31` would
give a single point and leave the whole unbounded obligation intact.

**Note that the `b, e` parameters are not cut at all** — and that is deliberate. They are bounded below (`2 ≤ b`, `2 ≤ e`) but not above, so they range
over an infinite set in *both* branches. A split on them would have to cut an unbounded parameter, which for a disequality conclusion gives no
advantage: the claim is that *no* admissible `(b, e)` realises `card(Partition n)`, and separating small from large `b` does not make either half
easier without a bound on `b` relative to `n`.

So the statement has three unbounded parameters and only one of them — `n` — has a lower bound that an interior cut can usefully complement. That is a
structural observation about the statement rather than a choice: **the number of parameters is not the number of usable axes.**

**The disequality conclusion again suggests no axis** (round 826's positive test): `Fintype.card (Nat.Partition n) ≠ b ^ e` mentions no parity, no
primality, no bound. With `n` unbounded above and `b, e` unbounded above, the range peel on `n` is the only available decomposition.

**Three hypotheses repeated in both branches** — `2 ≤ b`, `2 ≤ e`, and the relevant `n` bound. The `b, e` bounds are load-bearing in the same way as
round 826: with `b = 1` the disequality would be false for every `n`, so the branches would be unprovable rather than merely harder.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both branches are nonempty as ranges (`n = 31` and `n = 101`), so the split is sound.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_315828_R1` with **no `open` line** (verified by grep, round 621), and the
statement uses `Fintype.card` and `Nat.Partition` fully qualified — reproduced as written. **Addressability needed no test**: round 826 established
this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `30 < n → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e`
with full lines read (round 731).
-/

-- Reduction mo-315828.R1.H2.R1 of step mo-315828.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_315828_R1_H2_R1

/-- The finite portion of the tail, `(30, 100]`. -/
def H1 : Prop :=
  ∀ n b e : ℕ, 30 < n → n ≤ 100 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

/-- The far tail, `(100, ∞)`. -/
def H2 : Prop :=
  ∀ n b e : ℕ, 100 < n → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

theorem main : H1 → H2 → OMA.R_mo_315828_R1.H2 := by
  intro h1 h2 n b e h30 hb he
  by_cases h : n ≤ 100
  · exact h1 n b e h30 h hb he
  · exact h2 n b e (not_le.mp h) hb he

end OMA.R_mo_315828_R1_H2_R1
