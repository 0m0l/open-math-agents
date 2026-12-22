import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1

/-!
# Dyadic prime divisor bound from central binomial coefficients

Every prime `p` with `m < p ≤ 2 * m` divides `(2 * m).choose m`, so the product of
all primes in `d.primeFactors` strictly between `m` and `2 * m` divides
`d.gcd ((2 * m).choose m) ≤ (m + 1) ^ C`.
-/

-- Credit: @longvvy

namespace OMA.Proof.Erdos1052_R4_H1_R1_H2_R3_H1_R2_H1_R1_H2

open Finset

private lemma prod_primes_dvd_of_dvd {g : ℕ} (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ g) : (∏ p ∈ T, p) ∣ g := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha]
    have ha_info := hT a (mem_insert_self a T)
    have hT_sub : ∀ p ∈ T, p.Prime ∧ p ∣ g := fun p hp => hT p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime := (hT_sub p hp).1
      refine ha_info.1.coprime_iff_not_dvd.mpr fun hdiv => ?_
      rcases hp_prime.eq_one_or_self_of_dvd a hdiv with h1 | rfl
      · exact ha_info.1.ne_one h1
      · exact ha hp
    exact hcop.mul_dvd_of_dvd_of_dvd ha_info.2 (ih hT_sub)

theorem solution_H2 :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro d m C hd hm hg_le
  let S := d.primeFactors.filter (fun p => m ≤ p ∧ p ≤ 2 * m)
  let S' := S.erase m
  have hS_le : S.card ≤ S'.card + 1 := by
    by_cases hmS : m ∈ S
    · rw [← card_erase_add_one hmS]
    · dsimp only [S']
      rw [erase_eq_of_notMem hmS]
      omega
  let g := d.gcd ((2 * m).choose m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hS'_dvd : ∀ p ∈ S', p.Prime ∧ p ∣ g := by
    intro p hp
    have hp_ne : p ≠ m := (mem_erase.mp hp).1
    obtain ⟨hp_pf, hm_le, hp_le⟩ := mem_filter.mp (mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_dvd_2mf : p ∣ (2 * m).factorial := hp_prime.dvd_factorial.mpr hp_le
    have hp_ndvd_mf : ¬ p ∣ m.factorial := by
      intro hdiv
      have : p ≤ m := hp_prime.dvd_factorial.mp hdiv
      omega
    have hp_ndvd_sq : ¬ p ∣ m.factorial * m.factorial := fun hdiv =>
      (hp_prime.dvd_mul.mp hdiv).elim hp_ndvd_mf hp_ndvd_mf
    have hchoose : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h1
      linarith
    have hp_dvd_choose : p ∣ (2 * m).choose m := by
      rw [← hchoose] at hp_dvd_2mf
      exact (hp_prime.dvd_mul.mp hp_dvd_2mf).resolve_right hp_ndvd_sq
    exact ⟨hp_prime, Nat.dvd_gcd hp_dvd_d hp_dvd_choose⟩
  have hprod_dvd : (∏ p ∈ S', p) ∣ g := prod_primes_dvd_of_dvd S' hS'_dvd
  have hprod_le : (m + 1) ^ S'.card ≤ (m + 1) ^ C := by
    calc
      (m + 1) ^ S'.card = ∏ _p ∈ S', (m + 1) := by simp
      _ ≤ ∏ p ∈ S', p := by
        apply prod_le_prod'
        intro p hp
        have hp_ne : p ≠ m := (mem_erase.mp hp).1
        have hm_le : m ≤ p := (mem_filter.mp (mem_erase.mp hp).2).2.1
        omega
      _ ≤ g := Nat.le_of_dvd hg_pos hprod_dvd
      _ ≤ (m + 1) ^ C := hg_le
  have hS'_le : S'.card ≤ C :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < m + 1)).mp hprod_le
  exact hS_le.trans (Nat.add_le_add_right hS'_le 1)

end OMA.Proof.Erdos1052_R4_H1_R1_H2_R3_H1_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1.H2 :=
  OMA.Proof.Erdos1052_R4_H1_R1_H2_R3_H1_R2_H1_R1_H2.solution_H2
