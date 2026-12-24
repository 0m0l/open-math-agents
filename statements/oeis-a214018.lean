import Mathlib

/-!
# A214018: Average distance to the next power-of-two multiple of a prime

Source: https://oeis.org/A214018
-/

namespace OMA.S_oeis_a214018

/-- For the prime at zero-based index `n`, the least positive distance to a
number of the form `2 ^ m * q` for prime `q`. The next prime supplies a candidate
with `m = 0`. -/
noncomputable def distance (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ m q : ℕ,
    q.Prime ∧ Nat.nth Nat.Prime n + k = 2 ^ m * q}

/-- The mean of the first `n` terms is asymptotic to `c * log n`
for some `c` strictly between zero and one. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      Filter.Tendsto
        (fun n : ℕ => (∑ i ∈ Finset.range n, (distance i : ℝ)) / (n * Real.log n))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a214018
