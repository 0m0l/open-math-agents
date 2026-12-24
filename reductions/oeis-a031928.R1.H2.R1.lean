import OMAReductions.R_oeis_a031928_R1
import Mathlib

/-!
# Step `oeis-a031928.R1.H2.R1`: split off `n = 1`, where the exponent is `2`

`H2` of that reduction is a growth inequality relating consecutive terms:

    ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

The split is by `n = 1` versus `1 < n`, and the distinction is a change in the **exponent's regime**:

* `H1` — `n = 1`: the exponent is `1 + 1/1 = 2`, an **integer**. The claim becomes `a 2 < (a 1)²` — a single numerical
  relation between two specific values, with the exponent a whole number.
* `H2` — `1 < n`: the exponent `1 + 1/n` lies strictly between `1` and `2` and is **non-integer**. The claim is then that
  `a (n+1)` is bounded by a genuinely fractional power of `a n`, which is a different kind of estimate: for an integer
  sequence, a fractional power requires the ambient `ℝ` cast and does not reduce to polynomial reasoning.

So the split separates the one case with an integral exponent from the range where the right-hand side is a fractional
power. That is a qualitative difference in the inequality rather than merely the smallest index.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch; neither is an identity (round 638) — even at `n = 1` the
claim is the concrete `a 2 < (a 1)²`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a031928_R1`; its `open OMA.S_oeis_a031928` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** including `(1 + 1 / (n : ℝ))` with its real cast — the exponent must not be written as integer division
(rounds 668–669).

**Note on the preceding candidate:** `oeis-a379857.R1.H1` was tested first and rejected by `oma.sh check` in 0.43 s as
unaddressable; the file was removed immediately and no submission was made (rounds 651–652's policy).
-/

-- Reduction oeis-a031928.R1.H2.R1 of step oeis-a031928.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a031928_R1_H2_R1

open OMA.S_oeis_a031928

/-- The case `n = 1`, where the exponent is the integer `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

/-- The range `1 < n`, where the exponent is fractional. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a031928_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a031928_R1_H2_R1
