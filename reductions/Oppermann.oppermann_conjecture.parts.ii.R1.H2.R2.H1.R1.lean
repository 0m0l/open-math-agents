import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2
import Mathlib

/-!
# Step `Oppermann…parts.ii.R1.H2.R2.H1.R1`: split off the boundary value `x = 1001`

`H1` of that reduction is the prime-power half of Oppermann's conjecture in the second short interval:

    ∀ x, 1000 < x → ∃ n ∈ Ioo (x²) (x·(x+1)), IsPrimePow n

i.e. every interval `(x², x(x+1))` for `x > 1000` contains a prime power. The hypothesis `1000 < x` makes `1001` the
smallest admissible value, so the split is by `x = 1001` versus `1001 < x`:

* `H1` — `x = 1001`: the interval is `(1002001, 1003002)`. A **single finite search** over a concrete integer
  interval of length just over 1000, in which one prime power must be exhibited. No uniformity in `x` is needed.
* `H2` — `1001 < x`: the general case, where the existence must be argued for arbitrary `x` above the threshold —
  the substantive range, and the one in which the statement is genuinely Oppermann-type rather than a finite check.

Both branches are nonempty (`x = 1001` and `x = 1002` both satisfy `1000 < x`), so there is no empty branch. The witness
`n` is bound inside `Ioo` in each branch's conclusion, so `main` has no witness to choose between.

**Rules checked before writing:** parent declares `namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2`
(round 619); its `open Finset ArithmeticFunction` is repeated below (round 621); both branches inhabited (round 506/620).

This family was opened deliberately because it exposes **three** splittable hypotheses — per round 630's refined policy,
opening a family is worth its one-round cost only if several rounds follow in it.
-/

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H1.R1 of step
-- Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1

open Finset ArithmeticFunction

/-- The boundary value `x = 1001`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x → x = 1001 → ∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n

/-- The general case `1001 < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → x ≠ 1001 → ∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2.H1 := by
  intro h1 h2 x hx
  by_cases h : x = 1001
  · exact h1 x hx h
  · exact h2 x hx h

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1
