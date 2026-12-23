import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R41
import Mathlib

/-! If `p` is the least odd prime factor of a unitary perfect `n` and `p ∥ n`, then `p + 1`
divides `2 n`, because `∏ (1 + q^e) = 2 n`. An odd prime `r ∣ p + 1` then divides `n`, so
`p ≤ r ≤ (p+1)/2 < p`, which is absurd. Hence `p + 1` is a power of `2`. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hprod]
    have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa [hfac, add_comm] using this
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpow : ∀ r : ℕ, r.Prime → r ∣ p + 1 → r = 2 := by
    intro r hr hrd
    by_contra hr2
    have hrodd : r ≠ 2 := hr2
    have hr2n : r ∣ 2 * n := hrd.trans hdvd
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp hr2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hrodd
      · exact h
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hrodd
    have hev : 2 ∣ p + 1 := by
      rcases hpp.eq_two_or_odd with h | h
      · omega
      · omega
    have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hrodd)
    have h2r : 2 * r ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd hev hrd
    have := Nat.le_of_dvd (by omega) h2r
    have := hr.two_le
    omega
  have h0 : p + 1 ≠ 0 := by omega
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd h0 (p := 2)
    (fun {r} hr hrd => hpow r hr hrd)⟩
