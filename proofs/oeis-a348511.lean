import OMAStatements.S_oeis_a348511

/-
Counterexample k = 33045325117325 = 5^2 * 541 * 599 * 877 * 4651, not squarefree: the prime shift
is multiplicative, the next primes are 7, 547, 601, 881, 4657, and 7^2 * 547 * 601 * 881 * 4657 = 2 k + 1.
-/

open OMA.S_oeis_a348511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348511.main) := fun h => by
  have m : ∀ p b, p.Prime → b ≠ 0 → primeShift (b * p) = primeShift b * nextPrime p := fun p b x y => by
    simp only [primeShift, ← Nat.prod_factorization_eq_prod_primeFactors]; simp [*, Nat.factorization_mul y x.ne_zero, Finsupp.prod_add_index', pow_add]
  have r : ∀ q p, p < q ∧ q.Prime → (∀ n < q, ¬(p < n ∧ n.Prime)) → nextPrime p = q :=
    fun q p x b => (Nat.find_eq_iff _).2 ⟨x, b⟩
  simpa using h _ (by simp) (by simp) ⟨1, show primeShift (1 * 5 * 5 * 541 * 599 * 877 * 4651) = _ by
    rw [m, m, m, m, m, m, r 7, r 547, r 601, r 881, r 4657] <;> (try intro n a ⟨b, c⟩; interval_cases n) <;> norm_num [primeShift] at *⟩ 5 (by simp)
