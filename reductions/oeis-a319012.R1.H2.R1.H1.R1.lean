import OMAReductions.R_oeis_a319012_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a319012…H2.R1.H1.R1`: split off the least admissible index `n = 18`

`H1` of that reduction asserts that even indices above 16 never yield a square:

    ∀ n : ℕ, Even n → 16 < n → ¬ IsSquare (a n)

The hypotheses `Even n` and `16 < n` together admit the even integers above 16, whose least element is `18` (`16` itself is
excluded by the strict bound, and `17` is odd). The split is by `n = 18` versus `n ≠ 18`:

* `H1` — `n = 18`: the smallest admissible index, where the claim is the single non-squareness assertion `¬ IsSquare (a 18)` —
  a concrete arithmetic fact about one value.
* `H2` — `n ≠ 18`, so `n` is an even index at least `20`: the general range, where non-squareness must be argued for
  arbitrary admissible `n` — the substantive claim.

The boundary is `18` rather than the range bound `16` or the parity bound alone, because the admissible set is the
**intersection** of `Even n` with `16 < n`. Splitting at `n = 17` would have been an empty branch (odd), and at `n = 16` an
empty branch too (excluded by the strict bound) — both are round-506 traps, avoided by intersecting the hypotheses before
choosing the split point.

Both branches are nonempty (`n = 18` and `n = 20`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a319012_R1_H2_R1`; its `open OMA.S_oeis_a319012` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Even n → 16 < n → ¬ IsSquare (a n)` (rounds 668–669); free-target check with content deduplication
(round 681).

Selected with the legible-restrictive-hypothesis filter (rounds 685–686) — here the intersection of a parity condition and a
numeric bound, both syntactically readable.
-/

-- Reduction oeis-a319012.R1.H2.R1.H1.R1 of step oeis-a319012.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a319012_R1_H2_R1_H1_R1

open OMA.S_oeis_a319012

/-- The least admissible index `n = 18`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 16 < n → n = 18 → ¬ IsSquare (a n)

/-- The remaining admissible indices `n ≠ 18`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 16 < n → n ≠ 18 → ¬ IsSquare (a n)

theorem main : H1 → H2 → OMA.R_oeis_a319012_R1_H2_R1.H1 := by
  intro h1 h2 n hev hgt
  by_cases h : n = 18
  · exact h1 n hev hgt h
  · exact h2 n hev hgt h

end OMA.R_oeis_a319012_R1_H2_R1_H1_R1
