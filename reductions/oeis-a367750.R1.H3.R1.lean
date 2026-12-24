import OMAReductions.R_oeis_a367750_R1
import Mathlib

/-!
# Step `oeis-a367750.R1.H3.R1`: split off the least admissible `n = 1`

`H3` of that reduction asserts strict monotonicity of `a` on prime values:

    ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m

Two variables are quantified, and only one has an absolute floor:

| variable | hypotheses | least element |
|---|---|---|
| `n` | `1 ≤ n` (non-strict lower) | **`1`** |
| `m` | `n < m` (relative to `n`) | none — depends on `n` |

So the split is on `n` at **`1`**, supplied by the non-strict bound (round 904's rule: `1 ≤ n` ⇒ `1`).

**The relative bound `n < m` is not an admissible-set constraint on `m`.** It has no absolute floor — the least `m` is `n + 1`, which varies with `n`. So `m` cannot be split
on, exactly as round 916 found `q : ℚ` could not be split on despite having a legible bound. The difference here is that `m`'s bound is legible but **dependent**, whereas
`q`'s was legible but **dense**.

| reason a legible bound yields no axis | round |
|---|---|
| dense order (`q : ℚ`, `0 < q`) | 916 |
| **relative bound (`n < m`, no absolute floor)** | **917** |

Both are cases where legibility is present and the admissible-set computation is impossible, for different structural reasons.

**An honest uncertainty about the filter.** The branch `n = 1` carries the filter hypothesis `(a 1).Prime`, and `a`'s definition is opaque to me from the statement alone — I
cannot verify that `(a 1)` is prime. If it is not, the branch is vacuous.

Round 899 established the check ("the filtering hypothesis must hold at the boundary"), and here I **cannot complete it**. Round 506 rejected a split producing an empty
premise; this may be one.

The reduction is still formally correct — `H1 → H2 → parent` holds regardless of whether either branch is inhabited. But it may be proving nothing on that branch, and that
is a genuine quality limitation rather than a formal error. Recording it rather than presenting the split as clean.

**`(a n).Prime` and `(a m).Prime`** are filters on a *derived* quantity, so they cannot be used as axes either (round 913's derived-quantity principle would allow it, but the
derived quantity `a n` has no legible bound here).

**The conclusion `a n < a m`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a367750`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path**; absent from the 28,859-path set.

Both branches: `n = 1` and `n ≠ 1`. Whether either is inhabited depends on the prime filter, which I cannot check — noted above.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a367750_R1` with the single open;
namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the five-hypothesis chain.
-/

-- Reduction oeis-a367750.R1.H3.R1 of step oeis-a367750.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a367750_R1_H3_R1

open OMA.S_oeis_a367750

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → n = 1 → a n < a m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → n ≠ 1 → a n < a m

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1.H3 := by
  intro h1 h2 n m h1n hnm hpn hpm
  by_cases h : n = 1
  · exact h1 n m h1n hnm hpn hpm h
  · exact h2 n m h1n hnm hpn hpm h

end OMA.R_oeis_a367750_R1_H3_R1
