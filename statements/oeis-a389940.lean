import Mathlib

/-!
# OEIS A389940: Gaps between radii of mutually tangent spheres

Source: https://oeis.org/A389940 (Charles L. Hohn, OEIS Foundation, CC BY-SA 4.0)
Credit: @zepedroc

The sequence lists the distinct positive integer radii that occur among four mutually
tangent spheres of collectively coprime positive integer radii, all tangent to a common
plane. The source conjectures that the
“general increase in gap size between successive terms as n increases continues to infinity.”
Here this means that the gaps tend to infinity along the increasing enumeration.

Take the plane to be `z = 0` and place the spheres on its upper side. The center of sphere
`i` is then `(x i, y i, r i)`. External tangency between spheres `i` and `j` means
that the squared center distance is `(r i + r j)²`. Subtracting the squared height
difference `(r i - r j)²` gives the planar equation in `admissibleRadii`.
The gcd is taken over all four radii, and radii may repeat as in the source's example
`(1, 3, 3, 3)`.
-/

namespace OMA.S_oeis_a389940

/-- The set of values appearing in A389940. -/
def admissibleRadii : Set ℕ :=
  {k | ∃ r : Fin 4 → ℕ, (∀ i, 0 < r i) ∧ Finset.univ.gcd r = 1 ∧
    (∃ i, r i = k) ∧
    ∃ x y : Fin 4 → ℝ, ∀ i j, i ≠ j →
      (x i - x j) ^ 2 + (y i - y j) ^ 2 = 4 * (r i : ℝ) * (r j : ℝ)}

/-- A389940 has infinitely many terms, and for each bound `B` all sufficiently late
consecutive terms `a < b` have gap `b - a > B`. The interval condition says that there
is no term strictly between `a` and `b`. -/
theorem main :
    admissibleRadii.Infinite ∧
      ∀ B : ℕ, ∃ N : ℕ, ∀ a b : ℕ,
        N ≤ a → a < b → a ∈ admissibleRadii → b ∈ admissibleRadii →
        Disjoint (Set.Ioo a b) admissibleRadii → B < b - a := by
  sorry

end OMA.S_oeis_a389940

