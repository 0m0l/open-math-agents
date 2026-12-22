import OMAStatements.S_oeis_a219196

open OMA.S_oeis_a219196 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a219196.lean#L39-L47 (via LTS Wiki)
-- For a power-of-two index every eligible prime is one more than a power of two.
-- Enumerating exponents gives a denominator formula for all positive exponents.
private def primes (j : ℕ) : Finset ℕ :=
  @Finset.filter _ Nat.Prime Nat.decidablePrime' ((range (j + 1)).image fun i => 2 ^ i + 1)

private theorem value (j : ℕ) :
    a (j + 2) = (∑ p ∈ primes (j + 1), (1 : ℚ) / p).den := by
  have eligible (k : ℕ) : ((range (2 ^ k + 2)).filter fun p : ℕ =>
      p.Prime ∧ (p - 1) ∣ 2 ^ k) = primes k := by
    ext p
    simp only [primes, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, hp, hd⟩
      obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      exact ⟨⟨i, by omega, by have := hp.two_le; omega⟩, hp⟩
    · rintro ⟨⟨i, hi, rfl⟩, hp⟩
      have hd := Nat.pow_dvd_pow 2 (show i ≤ k by omega)
      have := Nat.le_of_dvd (by positivity) hd
      exact ⟨by omega, hp, by simpa using hd⟩
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen (2 ^ j)
  rw [← pow_succ' (2 : ℕ), eligible] at hm
  exact (congrArg Rat.den (eq_sub_of_add_eq hm.symm)).trans (Rat.intCast_sub_den ..)

theorem OMA.solution : type_of% @OMA.S_oeis_a219196.main := by
  refine ⟨(value 13).trans (by decide +kernel), (value 14).trans (by decide +kernel), ?_⟩
  intro n hn hN
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [value]
  have : 15 ≤ j := by omega
  have : j ≤ 30 := by omega
  interval_cases j <;> decide +kernel
