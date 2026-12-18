import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

-- Step PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H1: hypothesis H1 of reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  have big : ∀ n : ℕ, 2 ^ n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    intro n
    have e : (2:ℕ) ^ n = ∏ _i ∈ Finset.range n, (2:ℕ) := by simp
    rw [e]
    exact Finset.prod_le_prod' fun i _ => (Nat.prime_nth_prime i).two_le
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, h2, hp⟩ := h (a + 2)
  have hb := big n
  have hlt := Nat.lt_two_pow_self (n := n)
  refine ⟨_, ⟨hp, n, ?_⟩, ?_⟩
  · unfold Nat.kthPrimorial; omega
  · omega
