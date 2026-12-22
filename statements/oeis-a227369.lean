import Mathlib

namespace OMA.S_oeis_a227369

/-- A227183 computes the sum of the parts encoded by the runs of a
binary integer. The running part increases within a run and is emitted
at each change of bit, including the implicit leading zero. -/
def decode : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, part =>
    if n = 0 then 0 else
      let next := n / 2
      if n % 2 = next % 2 then decode fuel next (part + 1)
      else part + decode fuel next part

def partitionSum (code : ℕ) : ℕ := decode (code.log2 + 1) code 1

/-- A227368, the least code for each partition sum. The all-ones code
consisting of n bits already encodes the singleton partition of n. -/
def leastCode (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).find? fun i => partitionSum i == n).getD 0

/-- A227369, the positions where the partition sum first takes a new
value. The bound includes a code for each sum from 0 to n. -/
def newPosition (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).filter fun i => leastCode (partitionSum i) == i)[n]?.getD 0

/-- A227370 records the partition sums in order of first appearance. -/
def newSum (n : ℕ) : ℕ := partitionSum (newPosition n)

/-- The conjectural composition printed in A227369. -/
theorem main : ∀ n : ℕ, newPosition n = newSum (leastCode n) := by
  sorry

end OMA.S_oeis_a227369
