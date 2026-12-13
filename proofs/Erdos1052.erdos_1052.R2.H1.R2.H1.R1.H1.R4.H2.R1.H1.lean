import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1
import Mathlib

/-! Recover the unique supplier of each odd prime power from the product balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

private theorem route_prime_powers : H1 := by
  intro n hn
  dsimp only
  intro huniq
  let P := n.primeFactors
  let V := fun p : ℕ => p ^ n.factorization p
  let F := fun p => 1 + V p
  have hn0 := hn.2.ne'
  have hbal : ∏ p ∈ P, F p = 2 * n :=
    (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hself : ∏ p ∈ P, V p = n := prod_primeFactors_pow_self hn0
  have htwo : 2 ∈ P := by
    by_contra habs
    have hnd : ¬ 2 ∣ n := fun h => habs (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn0⟩)
    have hpow : 2 ^ P.card ∣ ∏ p ∈ P, F p := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (fun he => habs (he ▸ hp))
      change 2 ∣ 1 + V p
      rw [← even_iff_two_dvd, add_comm]
      exact (hodd.pow : Odd (V p)).add_one
    rw [hbal] at hpow
    have hcard := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn0)).mp hpow
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd] at hcard
    by_cases hempty : P = ∅
    · rw [hempty, Finset.prod_empty] at hbal
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp
        (show P.card = 1 by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty); omega)
      rw [hp, Finset.prod_singleton] at hbal hself
      change 1 + V p = 2 * n at hbal
      have h1 : n = 1 := by omega
      have hpMem : p ∈ P := by simp [hp]
      change p ∈ n.primeFactors at hpMem
      simp [h1] at hpMem
  have hval : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ F q →
      n.factorization r = (F q).factorization r := by
    intro q hq r hr hr2 hrd
    have hdn : r ∣ n := by
      have htot := hrd.trans (Finset.dvd_prod_of_mem F hq)
      rw [hbal] at htot
      exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left htot
    have hrMem : r ∈ P.erase 2 := Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hdn, hn0⟩⟩
    have hrest : ¬ r ∣ ∏ t ∈ P.erase q, F t := by
      intro hd
      obtain ⟨t, ht, htr⟩ := (hr.prime.dvd_finsetProd_iff F).mp hd
      obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
      exact hne (huniq r hrMem t ht q hq htr hrd)
    have heq := (Finset.mul_prod_erase P F hq).trans hbal
    have hout : (F q * ∏ t ∈ P.erase q, F t).factorization r = (2 * n).factorization r :=
      congrArg (fun m : ℕ => m.factorization r) heq
    have hf : F q ≠ 0 := by dsimp [F]; omega
    have hg : (∏ t ∈ P.erase q, F t) ≠ 0 := ne_of_gt (Finset.prod_pos fun t _ => by dsimp [F]; omega)
    have htwozero : (2 : ℕ).factorization r = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    rw [Nat.factorization_mul hf hg, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrest, htwozero,
      add_zero, zero_add] at hout
    exact hout.symm
  refine ⟨htwo, ?_, hval⟩
  intro r hr
  obtain ⟨hr2, hrMem⟩ := Finset.mem_erase.mp hr
  have hpr := Nat.prime_of_mem_primeFactors hrMem
  have hd : r ∣ ∏ p ∈ P, F p := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrMem) 2
  obtain ⟨q, hq, hrd⟩ := (hpr.prime.dvd_finsetProd_iff F).mp hd
  refine ⟨q, hq, (hpr.pow_dvd_iff_le_factorization (by dsimp [F]; omega)).mpr ?_⟩
  exact (hval q hq r hpr hr2 hrd).le

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.route_prime_powers
