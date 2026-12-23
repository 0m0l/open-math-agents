import Mathlib

/-!
# A401355: Denominators of convergents to log_2(9).

Source: https://oeis.org/A401355
Credit: @jagraj28

Source comment (OEIS A401355, entry authored by Miquel Cerda, Oct 22 2026):
  Since log_2(9) - 3 = log_2(9/8), the continued fractions of log_2(9) and log_2(9/8) differ
  only in the integer part, and their convergents have the same denominators: if N(n) is the
  numerator of the n-th convergent to log_2(9), then (N(n) - 3*a(n))/a(n) is the n-th
  convergent to log_2(9/8).

Interpretation choices:
- Continued fractions, convergents, numerators and denominators are Mathlib's
  `GenContFract.of`, `convs`, `nums` and `dens` (regular continued fraction of a real number).
  Indexing matches the OEIS offset 0: `dens 0 = 1` and `convs 0` is the integer part, so the
  0-th convergent to log_2(9) is 3/1 as in the entry's example.
- a(n) is the denominator of the n-th convergent to log_2(9), as in the name of the sequence,
  and N(n) the corresponding numerator.
- log_2 is `Real.logb 2`.
- The claim is stated in four parts: the identity log_2(9) - 3 = log_2(9/8); the two
  continued fractions have the same sequence of partial denominators (they differ only in the
  integer part, which differ by 3); the convergents have the same denominators; and the
  numerator relation (N(n) - 3*a(n))/a(n) = n-th convergent to log_2(9/8), for every n.
-/

namespace OMA.S_oeis_a401355

/-- The regular continued fraction of log_2(9). -/
noncomputable def cf9 : GenContFract ℝ := GenContFract.of (Real.logb 2 9)

/-- The regular continued fraction of log_2(9/8). -/
noncomputable def cf98 : GenContFract ℝ := GenContFract.of (Real.logb 2 (9 / 8))

/-- A401355: a(n) is the denominator of the n-th convergent to log_2(9). -/
noncomputable def a (n : ℕ) : ℝ := cf9.dens n

/-- N(n) is the numerator of the n-th convergent to log_2(9). -/
noncomputable def N (n : ℕ) : ℝ := cf9.nums n

theorem main :
    Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) ∧
    (cf9.s = cf98.s ∧ cf9.h = cf98.h + 3) ∧
    (∀ n : ℕ, cf98.dens n = a n) ∧
    (∀ n : ℕ, (N n - 3 * a n) / a n = cf98.convs n) := by
  sorry

end OMA.S_oeis_a401355
