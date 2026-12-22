import Mathlib

/-!
# Boolean ring of unitary divisors / Structure of unitary divisors?

Source: https://mathoverflow.net/questions/369751
Credit: @bry789123-star

The post puts on numbers the operations `a ⊕ b = a * b / gcd(a, b) ^ 2` and
`a ⊗ b = gcd(a, b)`, on sets of prime divisors of `n` the operations symmetric difference
and intersection, and for a set `U` of primes dividing `n` writes `rad(U)` for the product
of the primes in `U`. It states that `rad` respects both operations:
`rad(U Δ V) = rad(U) ⊕ rad(V)` and `rad(U ∩ V) = rad(U) ⊗ rad(V)`. That is what is stated here.
The post's other claims (the Boolean ring structure on the unitary divisors of `n`, the
isometric embedding) and its soft question about uses are not what is stated here.
-/

namespace OMA.S_mo_369751

theorem main : ∀ (n : ℕ) (U V : Finset ℕ), U ⊆ n.primeFactors → V ⊆ n.primeFactors →
    (∏ p ∈ symmDiff U V, p) =
      (∏ p ∈ U, p) * (∏ p ∈ V, p) / Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) ^ 2 ∧
    (∏ p ∈ U ∩ V, p) = Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) := by
  sorry

end OMA.S_mo_369751
