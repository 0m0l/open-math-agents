import Mathlib

/-!
# A282100: Mean length of prime-residue blocks

Source: https://oeis.org/A282100
-/

namespace OMA.S_oeis_a282100

/-- The length of the shortest block of primes starting at zero-based index
`start` whose residues modulo 100 sum to at least 100. A block exists since
every prime has positive residue modulo 100. -/
noncomputable def blockLength (start : ℕ) : ℕ :=
  sInf {len : ℕ | 100 ≤ ∑ i ∈ Finset.range len, Nat.nth Nat.Prime (start + i) % 100}

/-- The number of primes consumed after `n` consecutive blocks, starting at 2.
This is the sum of the first `n` terms of A282100. -/
noncomputable def primesConsumed : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let start := primesConsumed n
    start + blockLength start

/-- The original conjecture gives `e` as the limit of the mean block length. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (primesConsumed n : ℝ) / n)
      Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a282100
