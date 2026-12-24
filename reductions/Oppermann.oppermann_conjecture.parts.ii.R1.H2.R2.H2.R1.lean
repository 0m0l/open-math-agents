import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2
import Mathlib

/-!
# Step `Oppermann…parts.ii.R1.H2.R2.H2.R1`: split off the boundary value `x = 1001`

`H2` of that reduction is a weighted von Mangoldt second-moment bound on the interval `(x², x(x+1))`, valid whenever
that interval contains a prime power that is not itself prime:

    ∀ x, 1000 < x →
      (∃ n ∈ Ioo (x²) (x(x+1)), IsPrimePow n ∧ ¬ n.Prime) →
      (log(x(x+1)))² / 2  <  ∑_{n ∈ Ioo (x²) (x(x+1))} (vonMangoldt n)²

The hypothesis `1000 < x` makes `1001` the smallest admissible value, so the split is by `x = 1001` versus `1001 < x`:

* `H1` — `x = 1001`: the interval `(1002001, 1003002)` is a **fixed** finite set, so both the sum and the left-hand
  side are concrete numbers and the inequality is a single computation. The hypothesis about a non-prime prime power
  existing in that interval is likewise a concrete question about a specific range.
* `H2` — `1001 < x`: the general case, where the inequality must hold for arbitrary `x` above the threshold — the
  range in which the von Mangoldt moment is being compared to `(log x²)²/2` asymptotically, and in which the statement
  has real content.

Both branches are nonempty (`x = 1001` and `x = 1002` satisfy `1000 < x`), so no empty branch. The conclusion is a
single inequality, so the glue is a plain `by_cases`.

**Rules checked before writing:** parent declares `namespace OMA.R_Oppermann_…_R1_H2_R2` (round 619); its
`open Finset ArithmeticFunction` is repeated below (round 621); both branches inhabited (round 506/620). This is the
second of the family's three splittable hypotheses, per round 631's deliberate family choice.
-/

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H2.R1 of step
-- Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H2
-- Credit: @thread3d

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H2_R1

open Finset ArithmeticFunction

/-- The boundary value `x = 1001`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x → x = 1001 →
    (∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n ∧ ¬ n.Prime) →
    (Real.log ((x * (x + 1) : ℕ) : ℝ)) ^ 2 / 2 <
      ∑ n ∈ Ioo (x ^ 2) (x * (x + 1)), (vonMangoldt n) ^ 2

/-- The general case `1001 < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → x ≠ 1001 →
    (∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n ∧ ¬ n.Prime) →
    (Real.log ((x * (x + 1) : ℕ) : ℝ)) ^ 2 / 2 <
      ∑ n ∈ Ioo (x ^ 2) (x * (x + 1)), (vonMangoldt n) ^ 2

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2.H2 := by
  intro h1 h2 x hx
  by_cases h : x = 1001
  · exact h1 x hx h
  · exact h2 x hx h

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H2_R1
