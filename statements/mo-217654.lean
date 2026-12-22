import Mathlib
/-! # Primes with prescribed digits in two bases
https://mathoverflow.net/questions/217654

The unrestricted two-base estimate is false. At every binary length `n+2`
with `n ≥ 1`, the two highest binary positions and a non-units ternary
position occurring below the cutoff give legal prescriptions with zero
prime count. Positions are indexed from zero and expansions are padded
with leading zeroes within the window. -/
namespace OMA.S_mo_217654

def digit (b i x : ℕ) := x / b^i % b

theorem main : ∀ n : ℕ, 1 ≤ n →
  let N := 2^(n+2)
  let k := Nat.log 3 (N-1)
  0 < k ∧ 3^k < N ∧
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ digit 2 n p = 0 ∧
    digit 2 (n+1) p = 0 ∧ digit 3 k p = 1)).card = 0 := by sorry
end OMA.S_mo_217654
