import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3.H2 := by
  intro n hn hprod
  have hpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hn_ne1 : n ≠ 1 := by
      rintro rfl
      have := hn.1
      simp [Erdos1052.properUnitaryDivisors] at this
    have hne_empty : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      exact even_iff_two_dvd.mp (Odd.add_odd odd_one (hp_prime.odd_of_ne_two hp_ne2).pow)
    have hpow_dvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hprod]
      simpa using Finset.prod_dvd_prod_of_dvd _ _ hall_even
    have hnot2n : ¬ 2 ∣ n := fun h => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hpos.ne'⟩)
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.primeFactors.card := by omega
      have h4 : 4 ∣ 2 * n := dvd_trans (pow_dvd_pow 2 hge2) hpow_dvd
      obtain ⟨k, hk⟩ := h4
      exact hnot2n ⟨k, by omega⟩
    have hcard_eq1 : n.primeFactors.card = 1 := le_antisymm hcard_le1 (Finset.card_pos.mpr hne_empty)
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hfac := Nat.prod_factorization_pow_eq_self hpos.ne'
    have hnp : n = p ^ n.factorization p := by
      have h1 : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using hfac
      rw [hp_eq, Finset.prod_singleton] at h1
      exact h1.symm
    rw [hp_eq, Finset.prod_singleton] at hprod
    have h1n : 1 + n = 2 * n := by
      calc 1 + n = 1 + p ^ n.factorization p := congrArg (1 + ·) hnp
        _ = 2 * n := hprod
    exact hn_ne1 (by omega)
  have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
  have hv2_pos : 0 < n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2dvd
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hodd_ferm : Odd (1 + 2 ^ n.factorization 2) := by
    have hev : Even (2 ^ n.factorization 2) := even_iff_two_dvd.mpr (dvd_pow_self 2 hv2_pos.ne')
    simpa [add_comm] using hev.add_one
  have hdvd_ord : (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n := by
    have hpow_mul : 2 ^ n.factorization 2 * ordCompl[2] n = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 2
    have hdvd_2n : (1 + 2 ^ n.factorization 2) ∣ 2 ^ (n.factorization 2 + 1) * ordCompl[2] n := by
      have heq : 2 ^ (n.factorization 2 + 1) * ordCompl[2] n = 2 * n := by
        rw [pow_succ', mul_assoc, hpow_mul]
      rw [heq]; exact ⟨_, hsplit.symm⟩
    have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by have := Nat.odd_iff.mp hodd_ferm; omega)).symm.pow_right _
    exact hcop.dvd_of_dvd_mul_left hdvd_2n
  have hsum_eq : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
    have hfac_eq := congrArg (fun m => m.factorization 2) hsplit
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hfac_eq
    have hferm_zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.odd_iff.mp hodd_ferm; omega)
    omega
  exact ⟨h2mem, hdvd_ord, hsum_eq⟩
