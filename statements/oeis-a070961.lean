import Mathlib

/-!
# A070961: a(n) = Card{ k<=n | bigomega(k) != bigomega(n) }.

Source: https://oeis.org/A070961
Credit: @jagraj28

The source (comment of A070961, entry by Benoit Cloitre, May 16 2002): Conjecture: lim (+)
n ->infinity a(n)/n = 1 and lim (-) n ->infinity a(n)/n = 0,7....

Formalization choices.
1. bigomega is the number of prime factors counted with multiplicity, Mathlib's
   `ArithmeticFunction.cardFactors` (written Ω).
2. The offset of the sequence is 1 and k ranges over 1, ..., n (k = 0 is not counted). The
   definition below also gives a 0 = 0, which does not affect any limit.
3. lim (+) and lim (-) are read as the upper and lower limits (limsup and liminf) of the real
   sequence a(n)/n, which lies in [0, 1], so both are finite.
4. The value 0,7.... (decimal comma) is read as a real number whose decimal expansion begins
   0.7, that is, a number in the interval [7/10, 8/10).
-/

namespace OMA.S_oeis_a070961

open ArithmeticFunction

/-- `a n` is the number of `k` with `1 ≤ k ≤ n` and `Ω k ≠ Ω n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => cardFactors k ≠ cardFactors n)).card

/-- Cloitre's conjecture: the upper limit of `a n / n` is `1` and the lower limit is `0.7…`. -/
theorem main :
    Filter.limsup (fun n : ℕ => (a n : ℝ) / n) Filter.atTop = 1 ∧
      Filter.liminf (fun n : ℕ => (a n : ℝ) / n) Filter.atTop ∈ Set.Ico (7 / 10 : ℝ) (8 / 10) := by
  sorry

end OMA.S_oeis_a070961
