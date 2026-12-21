import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9

/-!
# Reduction of Bugeaud's Problem 10.9 to the oscillation bound on `Ω(3/2)`
Credit: @

Problem 10.9 is Mahler's problem: there is no Z-number.  As in
`Mahler32.mahler_conjecture.variants.consequence`, it suffices to know that the oscillation
`Ω(3/2)` of the fractional parts of `θ (3/2)^n` exceeds `1/2`.  A Z-number would keep all those
fractional parts in `[0, 1/2]`, hence force `Ω(3/2) ≤ 1/2`.

`H1` is the concrete inequality `1/2 < Ω(3/2)`, `H2` the contrapositive step to the nonexistence
of Z-numbers.  This is a different catalogue problem from `Mahler32.mahler_conjecture`, reached
through the same textbook implication.
-/

namespace OMA.R_Bugeaud09_problem_10_9_R1

/-- The concrete oscillation bound `1/2 < Ω(3/2)`. -/
def H1 : Prop :=
  (1 : ℝ) / 2 < Mahler32.Ω (3 / 2)

/-- A Z-number would force `Ω(3/2) ≤ 1/2`, so `1/2 < Ω(3/2)` rules Z-numbers out. -/
def H2 : Prop :=
  ((1 : ℝ) / 2 < Mahler32.Ω (3 / 2)) →
    ∀ (x : ℝ), IsZNumber x → False

theorem main : H1 → H2 → type_of% @Bugeaud09.problem_10_9 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Bugeaud09_problem_10_9_R1
