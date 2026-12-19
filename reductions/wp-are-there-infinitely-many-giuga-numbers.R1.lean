import OMAStatements.S_wp_are_there_infinitely_many_giuga_numbers
import Mathlib

/-!
# Giuga numbers: reduction to the squarefree "Giuga sum" form

A *Giuga number* is a composite `n` such that every prime `p ∣ n` satisfies `p ∣ n / p - 1`.
The classical reformulation (Giuga's original criterion: `∑ 1/p - ∏ 1/p ∈ ℤ`, cleared of
denominators) says that Giuga numbers are exactly the composite **squarefree** numbers `n` with

  `∑_{p ∣ n} n / p ≡ 1 (mod n)`.

* `H1` is this equivalence.  The reason is that `p² ∣ n` would force `p ∣ n / p`, which is
  incompatible with `p ∣ n / p - 1`, so Giuga numbers are squarefree; and for squarefree `n`,
  reducing the sum modulo each prime `p ∣ n` leaves exactly the term `n / p` (all the others are
  multiples of `p`), so the local conditions `n / p ≡ 1 (mod p)` assemble, over the distinct
  primes dividing `n`, into the single congruence modulo `n`.
* `H2` is the genuinely open core, now with no per-prime quantifier and no integer division
  inside a divisibility: there are infinitely many composite squarefree `n` whose Giuga sum
  `∑_{p ∣ n} n / p` is `≡ 1 (mod n)`.

The proof of `main` rewrites the set of Giuga numbers using `H1` and applies `H2`.
-/

-- Credit: @longvvy

namespace OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1

open scoped Nat

/-- Giuga numbers are exactly the composite squarefree numbers `n` whose Giuga sum
`∑_{p ∣ n} n / p` is congruent to `1` modulo `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, OMA.S_wp_are_there_infinitely_many_giuga_numbers.IsGiuga n ↔
    (1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (∑ p ∈ n.primeFactors, n / p) ≡ 1 [MOD n])

/-- There are infinitely many composite squarefree `n` with `∑_{p ∣ n} n / p ≡ 1 (mod n)`. -/
def H2 : Prop :=
  {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (∑ p ∈ n.primeFactors, n / p) ≡ 1 [MOD n]}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_giuga_numbers.main := by
  intro h1 h2
  have h : {n : ℕ | OMA.S_wp_are_there_infinitely_many_giuga_numbers.IsGiuga n} =
      {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (∑ p ∈ n.primeFactors, n / p) ≡ 1 [MOD n]} :=
    Set.ext fun n => h1 n
  rw [h]
  exact h2

end OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1
