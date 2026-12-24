import Mathlib

/-!
# No odd index-one Giuga numbers

Source: https://en.wikipedia.org/wiki/Giuga_number
Credit: @SkylerIreland

Call a positive integer `n` an index-one Giuga number if `n > 1` is composite and squarefree and,
summing over the distinct prime divisors `p` of `n`, `∑_{p ∣ n} n / p = n + 1`; equivalently
`∑_{p ∣ n} 1/p - ∏_{p ∣ n} 1/p = 1`. Is there an odd one? The problem asks to prove that every
index-one Giuga number is even, or to exhibit an odd one. No odd Giuga number of any index is
known (Grau and Oller-Marcén characterize Giuga numbers of index `a` as the solutions of
`n' = a n + 1`); this is the narrowest case, index one.

Each `n / p` below is exact division, as `p` divides `n`.
-/

namespace OMA.S_no_odd_index_one_giuga_numbers

/-- `n` is an index-one Giuga number: `n > 1` is composite and squarefree, and the sum of `n / p`
over the distinct prime divisors `p` of `n` equals `n + 1`. -/
def IsIndexOneGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∑ p ∈ n.primeFactors, n / p = n + 1

theorem main : ∀ n : ℕ, IsIndexOneGiuga n → Even n := by
  sorry

end OMA.S_no_odd_index_one_giuga_numbers
