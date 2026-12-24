import OMAStatements.S_oeis_a318510
import Mathlib

open OMA.S_oeis_a318510

-- @caa1982's argument: stern n is odd iff 3 does not divide n, so only p = 2
-- (nextPrime 2 = 3, stern 3 = 2) contributes to the 2-adic valuation.
theorem a318510_se (k : ℕ) (hk : 1 ≤ k) : stern (2 * k) = stern k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 2 * (j + 1) = 2 * j + 2 := by ring
  rw [e, stern]
  have h1 : (2 * j + 2) % 2 = 0 := by omega
  have h2 : (2 * j + 2) / 2 = j + 1 := by omega
  rw [if_pos h1, h2]

theorem a318510_so (k : ℕ) (hk : 1 ≤ k) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
  rw [e, stern]
  have h1 : ¬ (2 * j + 1 + 2) % 2 = 0 := by omega
  have h2 : (2 * j + 1 + 2) / 2 = j + 1 := by omega
  rw [if_neg h1, h2]

theorem a318510_par : ∀ m : ℕ, stern m % 2 = if 3 ∣ m then 0 else 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp [stern]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [a318510_se k (by omega), ih k (by omega)]
      split_ifs <;> omega
    · rw [a318510_so k (by omega), Nat.add_mod, ih k (by omega), ih (k + 1) (by omega)]
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> split_ifs <;> omega

theorem a318510_np (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime := by
  unfold nextPrime
  exact Nat.find_spec (Nat.exists_infinite_primes (p + 1))

theorem a318510_np2 : nextPrime 2 = 3 :=
  (Nat.find_eq_iff _).2 ⟨⟨le_rfl, Nat.prime_three⟩, fun n h ⟨h', _⟩ => by omega⟩

theorem a318510_v (p : ℕ) (hp : p.Prime) :
    (stern (nextPrime p)).factorization 2 = (if p = 2 then 1 else 0) ∧ stern (nextPrime p) ≠ 0 := by
  by_cases h2 : p = 2
  · subst h2
    rw [a318510_np2, show stern 3 = 2 by simp [stern]]
    simp [Nat.prime_two.factorization_self]
  · have hq := a318510_np p
    have hp2 := hp.two_le
    have h3 : ¬ 3 ∣ nextPrime p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.2).1 h
      omega
    have hodd := a318510_par (nextPrime p)
    rw [if_neg h3] at hodd
    have hne : stern (nextPrime p) ≠ 0 := by intro h; rw [h] at hodd; simp at hodd
    refine ⟨?_, hne⟩
    rw [if_neg h2]
    apply Nat.factorization_eq_zero_of_not_dvd
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a318510.main := by
  intro n hn
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
  unfold a
  rw [Nat.factorization_prod]
  · rw [Finset.sum_apply']
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single 2]
    · rw [(a318510_v 2 Nat.prime_two).1]; simp
    · intro p hp hne
      rw [(a318510_v p (Nat.prime_of_mem_primeFactors hp)).1, if_neg hne]; simp
    · intro h
      rw [Nat.factorization_eq_zero_of_not_dvd]
      · simp
      · intro hd
        exact h (Nat.mem_primeFactors.2 ⟨Nat.prime_two, hd, by omega⟩)
  · intro p hp
    exact pow_ne_zero _ (a318510_v p (Nat.prime_of_mem_primeFactors hp)).2
