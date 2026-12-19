import Mathlib

/-!
# MathOverflow 334309: 3-sums of odd primes for the first few odd numbers

Source: https://mathoverflow.net/questions/334309
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @hungryfish123.

The question calls a way of writing an odd number n > 7 as a sum of three odd primes a 3-sum,
two sums being distinct when they differ as sorted lists, and tabulates the 3-sum lists of the
first few odd numbers:

    9: (3,3,3)
    11: (3,3,5)
    13: (3,3,7), (3,5,5)
    15: (3,5,7), (5,5,5)
    17: (3,3,11), (3,7,7), (5,5,7)

Formalization notes:
* This formalizes only that table, the complete 3-sum lists of 9, 11, 13, 15 and 17. It contains
  the question's remarks that 9 and 11 have a unique 3-sum and that 13 has just two.
* Not formalized: Q1 (whether 9 and 11 are the only odd numbers > 7 with a unique 3-sum), Q2 (the
  two series visible in the plot), and the counts quoted for larger n such as 975 and 977.
* A 3-sum of n is a triple (p, q, r) of odd primes with p ≤ q ≤ r and p + q + r = n, so a sorted
  list is represented by a nondecreasing triple.
-/

namespace OMA.S_mo_334309

/-- The 3-sums of `n`: nondecreasing triples of odd primes with sum `n`. -/
def threeSums (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2 ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n

theorem main :
    threeSums 9 = {(3, 3, 3)} ∧
    threeSums 11 = {(3, 3, 5)} ∧
    threeSums 13 = {(3, 3, 7), (3, 5, 5)} ∧
    threeSums 15 = {(3, 5, 7), (5, 5, 5)} ∧
    threeSums 17 = {(3, 3, 11), (3, 7, 7), (5, 5, 7)} := by
  sorry

end OMA.S_mo_334309
