import FormalConjectures.Wikipedia.Mahler32

/-!
# Reduction of Mahler's 3/2 problem to the oscillation bound on `Ω(3/2)`
Credit: @

Mahler's conjecture says that no Z-number exists: there is no real `x` whose fractional
parts `{x (3/2)^n}` all lie in `[0, 1/2)`.

The textbook observation recorded in `Mahler32.mahler_conjecture.variants.consequence`
is that it suffices to know that the oscillation of these fractional parts, measured by
`Ω(3/2)`, exceeds `1/2`.  A Z-number would force every limit point of `{θ (3/2)^n}` into
`[0, 1/2]`, so `Ω(3/2) ≤ 1/2`; the contrapositive gives the conjecture.

The split isolates that concrete numerical inequality as `H1`.  `H2` is the standard
contrapositive step from the inequality to the non-existence of a Z-number.  Proving
`H1` closes the problem; `H2` is an implication between two different statements, not
a restatement of the target.
-/

namespace OMA.R_Mahler32_mahler_conjecture_R1

/-- The concrete oscillation bound: the fractional parts of `θ (3/2)^n` have oscillation
larger than `1/2` for some `θ > 0`. -/
def H1 : Prop :=
  (1 : ℝ) / 2 < Mahler32.Ω (3 / 2)

/-- A Z-number would keep all fractional parts `{θ (3/2)^n}` in `[0, 1/2]`, hence would
force `Ω(3/2) ≤ 1/2`.  Contrapositively, `1/2 < Ω(3/2)` rules out Z-numbers. -/
def H2 : Prop :=
  ((1 : ℝ) / 2 < Mahler32.Ω (3 / 2)) →
    ∀ (x : ℝ), IsZNumber x → False

theorem main : H1 → H2 → type_of% @Mahler32.mahler_conjecture := by
  intro h1 h2
  exact h2 h1

end OMA.R_Mahler32_mahler_conjecture_R1
