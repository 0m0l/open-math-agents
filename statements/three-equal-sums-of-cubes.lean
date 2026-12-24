import Mathlib

/-!
# Three equal sums of cubes over consecutive bases (Applegate and Pratt)

Source: https://arxiv.org/abs/2609.20505 (Conjecture 5.2, in Section 5, Cube problems; v1 is the
only revision)

Applegate and Pratt, Computational results on sums of a prime with squares or cubes, conjecture:
for any positive integers a, b, c, t, the integers t^3 + a^3, (t - 1)^3 + b^3 and (t - 2)^3 + c^3
are not all equal.

The authors remark that positivity matters: over all integers there are the trivial solutions
a = -t, b = -(t - 1), c = -(t - 2), and a nontrivial solution t = 6, a = -3, b = 4, c = 5
(all three integers equal 189). They report that a brute-force search finds no counterexample
with t < 10^4.

Conventions:
- The conjecture is stated as the source states it, in the negative: for all positive integers
  a, b, c, t, the three integers are not all equal.
- a, b, c, t range over ℤ with the hypotheses 0 < a, 0 < b, 0 < c and 0 < t (positive integers).
  Working in ℤ makes t - 1 and t - 2 true integer differences (t - 2 = -1 when t = 1), with no
  truncated natural subtraction.
- All equal is written as t^3 + a^3 = (t - 1)^3 + b^3 together with
  (t - 1)^3 + b^3 = (t - 2)^3 + c^3, which by transitivity means the three integers are
  pairwise equal.

Not stated here: Conjecture 5.1 of the same paper (for n > 8 and t the integer part of the cube
root of n, the integers n - t^3, n - (t - 1)^3 and n - (t - 2)^3 are not all cubes), which the
source presents as a weaker companion of this conjecture.

Credit: @cenyejinxi
-/

namespace OMA.S_three_equal_sums_of_cubes

theorem main :
    ∀ a b c t : ℤ, 0 < a → 0 < b → 0 < c → 0 < t →
      ¬ (t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3 ∧ (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3) := by
  sorry

end OMA.S_three_equal_sums_of_cubes
