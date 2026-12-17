import OMAReductions.R_mse_948616_R1
import Mathlib

-- Step mse-948616.R1.H1 (Korselt-style). Let m = d+1 be squarefree and L the product of q - 1 over
-- the primes q dividing m. There are arbitrarily large primes p = 1 mod L. For such p > m the number
-- n = p*m is squarefree, n - d = m*(p-1) + 1, and q - 1 divides m*(p-1) for every prime q | n, so by
-- Fermat every prime factor of n divides a^(n-d) - a; hence n does.

namespace OMA.Korselt

theorem fermat_dvd (q : ℕ) (hq : q.Prime) (E : ℕ) (hE : q - 1 ∣ E) (a : ℤ) :
    (q : ℤ) ∣ a ^ (E + 1) - a := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases ha : (a : ZMod q) = 0
  · rw [ha]; simp
  · obtain ⟨k, rfl⟩ := hE
    rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul, sub_self]

theorem sqfree_dvd (n : ℕ) (hn : Squarefree n) (x : ℤ)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → (q : ℤ) ∣ x) : (n : ℤ) ∣ x := by
  rw [Int.natCast_dvd]
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    have := h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    exact Int.natCast_dvd.mp this

end OMA.Korselt

theorem OMA.solution : OMA.R_mse_948616_R1.H1 := by
  intro d hsq
  set m := d + 1 with hm
  set L := ∏ q ∈ m.primeFactors, (q - 1) with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Finset.prod_ne_zero_iff]
    intro q hq
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, hpgt, hpmod⟩ := Nat.exists_prime_gt_modEq_one (max N m) hL0
  have hpN : N < p := lt_of_le_of_lt (le_max_left _ _) hpgt
  have hpm : m < p := lt_of_le_of_lt (le_max_right _ _) hpgt
  have hLdvd : L ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hpmod.symm
  have hcop : Nat.Coprime p m := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hsqn : Squarefree (p * m) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩
  have hexp : p * m - d = m * (p - 1) + 1 := by
    have h1 : p * m = m * (p - 1) + m := by
      have : p = (p - 1) + 1 := by have := hp.one_lt; omega
      nth_rewrite 1 [this]; ring
    omega
  have hvalid : OMA.S_mse_948616.Valid d (p * m) := by
    refine ⟨?_, ?_⟩
    · have : 1 * m ≤ p * m := Nat.mul_le_mul_right m hp.one_lt.le
      omega
    · intro a
      rw [hexp, Int.modEq_iff_dvd]
      have key : ((p * m : ℕ) : ℤ) ∣ a ^ (m * (p - 1) + 1) - a := by
        apply OMA.Korselt.sqfree_dvd _ hsqn
        intro q hq hqd
        apply OMA.Korselt.fermat_dvd q hq
        rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          rw [this]
          exact Dvd.intro_left m rfl
        · have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, h, by omega⟩
          have h1 : q - 1 ∣ L := Finset.dvd_prod_of_mem (fun q => q - 1) hmem
          exact (h1.trans hLdvd).mul_left m
      have := key.neg_right
      simpa using this
  have := hN ⟨hp, hvalid⟩
  omega
