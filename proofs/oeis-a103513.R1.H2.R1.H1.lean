import OMAReductions.R_oeis_a103513_R1_H2_R1
import Mathlib

private lemma odd_half_primorial {m : ℕ} (hm : 2 ≤ m) :
    2 * (primorial m / 2) = primorial m ∧ ¬ (2 ∣ primorial m / 2) := by
  set S := (Finset.range (m + 1)).filter Nat.Prime
  have h2_mem : (2 : ℕ) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hprod : primorial m = 2 * ∏ p ∈ S.erase 2, p := by
    unfold primorial
    change (∏ p ∈ S, p) = 2 * ∏ p ∈ S.erase 2, p
    rw [← Finset.mul_prod_erase S (fun p => p) h2_mem]
  have hdiv : primorial m / 2 = ∏ p ∈ S.erase 2, p := by
    rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
  refine ⟨by rw [hdiv, ← hprod], ?_⟩
  rw [hdiv]
  have hcop : Nat.Coprime 2 (∏ p ∈ S.erase 2, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hp_ne2 : 2 ≠ p := (Finset.mem_erase.mp hp).1.symm
    exact (Nat.coprime_primes Nat.prime_two hp_prime).mpr hp_ne2
  exact Nat.prime_two.coprime_iff_not_dvd.mp hcop

theorem OMA.solution : OMA.R_oeis_a103513_R1_H2_R1.H1 := by
  intro k n hk hn1 hbound hsieve
  set pk := Nat.nth Nat.Prime (k - 1)
  have hpk_prime : pk.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k - 1)
  have hpk_ge2 : 2 ≤ pk := hpk_prime.two_le
  obtain ⟨hmul2, hnot2⟩ := odd_half_primorial hpk_ge2
  set D := primorial pk / 2 - 2 ^ n
  have hD_ge2 : 2 ≤ D := by dsimp [D]; omega
  have hD_add : D + 2 ^ n = primorial pk / 2 := Nat.sub_add_cancel (by omega)
  by_contra hnp
  set q := D.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ D := Nat.minFac_dvd D
  have hqsq : q ^ 2 ≤ D := Nat.minFac_sq_le_self (by omega) hnp
  by_cases hq_le : q ≤ pk
  · by_cases hq2 : q = 2
    · rw [hq2] at hqd
      have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h2half : 2 ∣ primorial pk / 2 := by rw [← hD_add]; exact dvd_add hqd h2pow
      exact hnot2 h2half
    · have hq_mem : q ∈ (Finset.range (pk + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
      have hq_prim : q ∣ 2 * (primorial pk / 2) := by
        rw [hmul2]; exact Finset.dvd_prod_of_mem _ hq_mem
      have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
      have hq_half : q ∣ primorial pk / 2 := hcop2.dvd_of_dvd_mul_left hq_prim
      have hq_pow : q ∣ 2 ^ n := (Nat.dvd_add_right hqd).mp (by rwa [hD_add])
      exact hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_pow)).resolve_left hq.ne_one)
  · exact hsieve q hq (by omega) hqsq hqd
