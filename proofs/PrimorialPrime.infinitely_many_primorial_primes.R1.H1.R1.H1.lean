import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, h2, hp⟩ := h (N + 1)
  have hge : 2 ^ n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    calc 2 ^ n = ∏ _i ∈ Finset.range n, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
        Finset.prod_le_prod' (fun i _ => (Nat.prime_nth_prime i).two_le)
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨(∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1, ⟨hp, n, ?_⟩, by omega⟩
  unfold Nat.kthPrimorial
  omega
