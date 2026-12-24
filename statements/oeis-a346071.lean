import Mathlib

/-!
# Cubes with three representations as sums of three positive cubes (OEIS A346071)

Source: https://oeis.org/A346071
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

The sequence is connected with Euler's sum-of-powers problem. Its third example is
`54^3 = 45^3 + 36^3 + 27^3 = 48^3 + 36^3 + 6^3 = 53^3 + 19^3 + 12^3`.
Scaling these three representations shows that arbitrarily large cubes have at least three
representations as a sum of three positive cubes with strictly decreasing entries.

Formalized: the scaled infinite family of three distinct representations. The three first components
are pairwise different, so the three representations are distinct. NOT formalized: minimality of
`54`, the exact values of the sequence, or the asymptotic distribution of numbers with more
representations.
-/

namespace OMA.S_oeis_a346071

/-- A strictly decreasing representation of `m^3` as a sum of three positive cubes. -/
def Rep (m x y z : ℕ) : Prop :=
  0 < z ∧ z < y ∧ y < x ∧ m ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Every positive scale of `54` has three distinct strictly decreasing representations. -/
theorem main : ∀ t : ℕ, 0 < t →
    Rep (54 * t) (45 * t) (36 * t) (27 * t) ∧
    Rep (54 * t) (48 * t) (36 * t) (6 * t) ∧
    Rep (54 * t) (53 * t) (19 * t) (12 * t) ∧
    45 * t ≠ 48 * t ∧ 45 * t ≠ 53 * t ∧ 48 * t ≠ 53 * t := by
  sorry

end OMA.S_oeis_a346071
