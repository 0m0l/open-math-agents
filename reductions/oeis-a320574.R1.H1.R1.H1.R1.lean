import OMAReductions.R_oeis_a320574_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a320574…R1.H1.R1.H1.R1`: split off the least admissible index `n = 4`

`H1` of that reduction asserts that optimal permutations are never involutions:

    ∀ n : ℕ, Even n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

The hypotheses `Even n` and `3 < n` together admit the even integers above 3, whose least element is `4` (`4` is even and
`3 < 4`; the neighbouring candidates `3` — odd — and `2` — not above 3 — are both excluded). The split is by `n = 4` versus
`n ≠ 4`:

* `H1` — `n = 4`: the smallest admissible index, where the claim reduces to a statement about the finite set `opt 4` — that
  none of its members is an involution. With `n = 4` the permutation group is small enough that `opt 4` is a concrete finite
  object.
* `H2` — `n ≠ 4`, so `n` is even and at least `6`: the general range, where `opt n` grows and the non-involution property
  must be argued structurally rather than by enumeration.

The boundary is `4`, derived from intersecting `Even n` with `3 < n` — not from either bound alone. Splitting at `n = 3`
would give an odd (empty) branch and at `n = 2` a branch excluded by `3 < n`; both are round-506 traps avoided by reading
off the admissible set first.

Both branches are nonempty (`n = 4` and `n = 6`), so no empty branch; the conclusion `∀ σ ∈ opt n, σ⁻¹ ≠ σ` is a
universally-quantified statement over a set, so `main` carries it unchanged into both branches without choosing any witness.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a320574_R1_H1_R1`; its `open OMA.S_oeis_a320574` is
repeated below (round 621 — `opt` is used unqualified); both branches nonempty (round 506/620); decidable axis, no existential
witness to choose (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `Even n → 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ` (rounds 668–669), including the `σ⁻¹` notation; free-target
check with content deduplication (round 681).
-/

-- Reduction oeis-a320574.R1.H1.R1.H1.R1 of step oeis-a320574.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a320574_R1_H1_R1_H1_R1

open OMA.S_oeis_a320574

/-- The least admissible index `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 < n → n = 4 → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

/-- The remaining admissible indices `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 3 < n → n ≠ 4 → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H1_R1.H1 := by
  intro h1 h2 n hev hgt
  by_cases h : n = 4
  · exact h1 n hev hgt h
  · exact h2 n hev hgt h

end OMA.R_oeis_a320574_R1_H1_R1_H1_R1
