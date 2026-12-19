import Mathlib

namespace OMA.S_oeis_a095180

open Filter
open scoped Topology

/-- Decimal digit reversal, with any resulting leading zeroes discarded. -/
def reverseDigits (p : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 p).reverse

/-- The number of terms emitted when scanning the first `n` primes. -/
noncomputable def reversalCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (reverseDigits (Nat.nth Nat.Prime i)).Prime).card

/-- The total Benford mass of the four possible leading digits of a reversed
multi-digit prime. -/
noncomputable def benfordMass : ℝ :=
  ∑ d ∈ ({1, 3, 7, 9} : Finset ℕ), Real.logb 10 (1 + 1 / (d : ℝ))

/-- The statistic in the A095180 conjecture. The four-digit mass and the
reversal frequency give the reported value 2.05931 at 50,000 input primes. -/
noncomputable def statistic (n : ℕ) : ℝ :=
  benfordMass ^ 2 / ((reversalCount n : ℝ) / (n : ℝ))

theorem main : ¬ Tendsto statistic atTop (𝓝 2) := by
  sorry

end OMA.S_oeis_a095180
