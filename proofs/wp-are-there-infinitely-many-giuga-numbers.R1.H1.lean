import OMAReductions.R_wp_are_there_infinitely_many_giuga_numbers_R1

-- Step wp-are-there-infinitely-many-giuga-numbers.R1.H1: hypothesis H1 of reduction wp-are-there-infinitely-many-giuga-numbers.R1
-- Credit: @survexman
-- H1 := Giuga numbers are exactly the composite squarefree n with ∑_{p ∣ n} n / p ≡ 1 (mod n).
-- Proof: for a prime p ∣ n every term n / q with q ≠ p is a multiple of p, so the sum is
-- ≡ n / p (mod p). Hence the sum is ≡ 1 mod every prime factor iff each n / p ≡ 1 (mod p);
-- a Giuga number is squarefree (p² ∣ n would give p ∣ n / p and p ∣ n / p - 1), and for
-- squarefree n the prime factors multiply to n, so the local congruences give the one mod n.

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1.H1 := by
  have sum_mod : ∀ n p : ℕ, p.Prime → p ∣ n → n ≠ 0 →
      (∑ q ∈ n.primeFactors, n / q) ≡ n / p [MOD p] := by
    intro n p hp hpn hn
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hS : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
      apply Finset.dvd_sum
      intro q hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqprime, hqn, -⟩ := Nat.mem_primeFactors.mp hq'
      have h1 : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hqprime).mp h) (Ne.symm hqp)
      · exact h
    have : (∑ q ∈ n.primeFactors.erase p, n / q) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hS
    simpa using Nat.ModEq.add_left (n / p) this
  intro n
  constructor
  · rintro ⟨⟨h1, hnp⟩, hg⟩
    have hn0 : n ≠ 0 := by omega
    have hdivpos : ∀ p, p.Prime → p ∣ n → 1 ≤ n / p := fun p hp hpn =>
      Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpn : p ∣ n := dvd_trans (Dvd.intro p rfl) hpp
      have ha : p ∣ n / p := Nat.dvd_div_of_mul_dvd hpp
      have hb := hg p hp hpn
      have hc : p ∣ n / p - (n / p - 1) := Nat.dvd_sub ha hb
      have h1' : n / p - (n / p - 1) = 1 := by have := hdivpos p hp hpn; omega
      rw [h1'] at hc
      exact hp.one_lt.ne' (Nat.dvd_one.mp hc)
    refine ⟨h1, hnp, hsq, ?_⟩
    obtain ⟨p0, hp0, hp0n⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hsum1 : 1 ≤ ∑ q ∈ n.primeFactors, n / q := by
      have hmem : p0 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp0, hp0n, hn0⟩
      exact le_trans (hdivpos p0 hp0 hp0n)
        (Finset.single_le_sum (f := fun q => n / q) (fun _ _ => Nat.zero_le _) hmem)
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hsum1]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
      have e1 : (∑ q ∈ n.primeFactors, n / q) ≡ n / p [MOD p] := sum_mod n p hpp hpn hn0
      have e2 : 1 ≡ n / p [MOD p] := (Nat.modEq_iff_dvd' (hdivpos p hpp hpn)).mpr (hg p hpp hpn)
      exact (Nat.modEq_iff_dvd' hsum1).mp (e2.trans e1.symm)
  · rintro ⟨h1, hnp, -, hmod⟩
    refine ⟨⟨h1, hnp⟩, ?_⟩
    intro p hp hpn
    have hn0 : n ≠ 0 := by omega
    have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have e1 := sum_mod n p hp hpn hn0
    have e2 : (∑ q ∈ n.primeFactors, n / q) ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpn hmod
    have e3 : 1 ≡ n / p [MOD p] := e2.symm.trans e1
    exact (Nat.modEq_iff_dvd' hpos).mp e3
