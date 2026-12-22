import Mathlib

/-!
# A335297: Integers k such that for all m>k, d(m)/m < d(k)/k where d(j) = Min_{p & q odd primes, 2*j = p+q, p <= q} (q-p)/2.

Source: https://oeis.org/A335297
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a335297

noncomputable section

/-- Unordered representations of `2*j` as a sum of two odd primes. -/
def goldbachPairs (j : ℕ) : Set (ℕ × ℕ) :=
  {pq | Odd pq.1 ∧ Odd pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧
    pq.1 ≤ pq.2 ∧ 2 * j = pq.1 + pq.2}

/-- The number `Gs(j)` of unordered Goldbach representations. -/
def gs (j : ℕ) : ℕ := (goldbachPairs j).ncard

/-- Half the least difference between the two primes in such a representation. -/
def d (j : ℕ) : ℝ :=
  sInf ((fun pq : ℕ × ℕ => ((pq.2 : ℝ) - (pq.1 : ℝ)) / 2) '' goldbachPairs j)

/-- The ratio `d(j)/j` from the source. -/
def r (j : ℕ) : ℝ := d j / (j : ℝ)

/-- A strict future record of the ratio. -/
def IsRecord (k : ℕ) : Prop := ∀ m > k, r m < r k

/-- The records in increasing order, with `a(0)=3` as specified by OEIS. -/
def a : ℕ → ℕ
  | 0 => 3
  | n + 1 => sInf {k : ℕ | a n < k ∧ IsRecord k}

/-- On every interval between successive records, a ratio at least as large
as the next record forces the existence of a Goldbach representation. -/
theorem main : ∀ n m : ℕ, a n ≤ m → m < a (n + 1) →
    r (a (n + 1)) ≤ r m → 1 ≤ gs m := by
  sorry

end

end OMA.S_oeis_a335297

