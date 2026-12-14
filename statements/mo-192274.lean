import Mathlib

/-!
# Which integers are orders of elements of S_n? (Landau's function g(n) as an explicit knapsack)
Source: https://mathoverflow.net/questions/192274

Landau's function g(n) is the largest order of an element of the symmetric group S_n.  The asker wants to
compute g(n) efficiently (or in closed form along some sequence), noting that g(n) is the largest lcm of a
partition of n.

Claim (Landau's classical criterion, made explicit): a natural number k is the order of some permutation of
n points iff k > 0 and the sum of the prime-power parts of k, namely the sum over the primes p dividing k of
p^(v_p(k)), is at most n.  (Here `k.factorization p` is the exponent v_p(k).)  Consequently
g(n) = max { k : sum_{p | k} p^(v_p k) <= n }, i.e. g(n) is the optimum of a knapsack problem over pairwise
coprime prime powers q_1,...,q_r with q_1 + ... + q_r <= n and value q_1 * ... * q_r, which is solved by
dynamic programming over the primes <= n in time polynomial in n.  This replaces the search over all
partitions of n (whose number grows like exp(c sqrt n)) by a search over sets of prime powers.
-/

namespace OMA.S_mo_192274

theorem main : ∀ n k : ℕ,
    (∃ σ : Equiv.Perm (Fin n), orderOf σ = k) ↔
      (0 < k ∧ ∑ p ∈ k.primeFactors, p ^ k.factorization p ≤ n) := by
  sorry

end OMA.S_mo_192274
