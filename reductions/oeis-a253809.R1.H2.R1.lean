import OMAReductions.R_oeis_a253809_R1
import Mathlib

/-!
# Step `oeis-a253809.R1.H2.R1`: split the uniqueness claim into its two coordinates

`H2` of that reduction is the complement of its sibling `H1` (reduced at round 816): the same uniqueness claim, but for the range `z > 25`
instead of `z ≤ 25`:

    ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z →
      x = x' ∧ y = y'

The conclusion is a **conjunction** at parenthesis depth 0 and splits into its two halves:

* `H1` — `x = x'`: the first coordinate is determined by `z`.
* `H2` — `y = y'`: the second coordinate is determined by `z`.

`main` is `fun x y x' y' z hz hm1 hm2 => ⟨hA … , hB …⟩`.

**The two siblings partition `ℕ` at `25`.** `H1` covers `z ≤ 25`, this covers `25 < z`, so together they cover every `z` — the complement
structure of rounds 685/695, 759/760, 763/764, 789/790 and others. But note the **asymmetry**: `H1`'s range is finite (26 values of `z`) and this
one is infinite. So the pair decomposes the uniqueness claim into a finite check and an unbounded argument.

**The boundary is written as a strict complement, not as a successor.** `H1` has `z ≤ 25` and this has `25 < z` — literal negations of one
another, the round-767 pattern rather than the numeral-plus-successor form of rounds 763/764. So the two ranges meet exactly at `25` with no gap
and no overlap, and the split point reads directly off the two statements.

**The asymmetric-proof structure of round 816 carries over unchanged.** Uniqueness of the ordered pair is the conjunction of uniqueness of each
coordinate, and the two are proved differently: `x` by minimality (it is the smaller of the two remaining coordinates), `y` as forced by the
Markoff equation `x² + y² + z² = 3xyz` once `x` and `z` are fixed. So the branches remain genuinely different obligations.

**Primes preserved** (round 816's note): `x, y` and `x', y'` are distinct variables, and both `IsOrderedMarkoff x y z` and
`IsOrderedMarkoff x' y' z` were reproduced with their differing arguments. Dropping a prime would collapse the claim to `x = x` while still
compiling.

**Four hypotheses repeated in both branches** (rounds 754, 760, 782, 785, 786).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's `open OMA.S_oeis_a253809` appears **before** the `namespace` declaration; repeated below inside the
namespace, where it takes effect for this file (round 621). **Addressability needed no test**: round 816 established this parent is addressable
via its `H1`, and round 748's per-parent rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the hypothesis chain with full lines read (round 731) —
the strict bound `25 < z` was reproduced as written rather than rewritten as `26 ≤ z`.
-/

-- Reduction oeis-a253809.R1.H2.R1 of step oeis-a253809.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a253809_R1_H2_R1

open OMA.S_oeis_a253809

/-- The first coordinate is determined by the third, for `z > 25`. -/
def H1 : Prop :=
  ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → x = x'

/-- The second coordinate is determined by the third, for `z > 25`. -/
def H2 : Prop :=
  ∀ x y x' y' z : ℕ, 25 < z → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → y = y'

theorem main : H1 → H2 → OMA.R_oeis_a253809_R1.H2 := by
  intro h1 h2 x y x' y' z hz hm1 hm2
  exact ⟨h1 x y x' y' z hz hm1 hm2, h2 x y x' y' z hz hm1 hm2⟩

end OMA.R_oeis_a253809_R1_H2_R1
