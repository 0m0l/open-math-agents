import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R1.H3`

Proves Subbarao's 2-adic prime-count inequality `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`
for every unitary perfect number `n`.
-/

open Finset

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma prod_primeFactors_pow_add_one_eq_two_mul {n : ℕ}
    (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn_pos : 0 < n := hup.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsum_prop : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d = n := hup.1
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum_all : ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = 2 * n := by
    rw [sum_insert hn_not_mem, hsum_prop]
    ring
  rw [← hsum_all]
  have hprod_expand :
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
        ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, p ^ n.factorization p := by
    have h := Finset.prod_add (fun p => p ^ n.factorization p) (fun _ => (1 : ℕ)) n.primeFactors
    simpa only [Finset.prod_const_one, mul_one] using h
  rw [hprod_expand]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    have hSsub : S ⊆ n.primeFactors := mem_powerset.mp hS
    set d := ∏ p ∈ S, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hde : d * e = n := by
      have h1 : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
          (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_sdiff hSsub
      rw [mul_comm, h1]
      exact prod_primeFactors_pow_eq_self hn_ne
    have hd_pos : 0 < d := by
      refine Finset.prod_pos fun p hp => ?_
      exact pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hde.symm⟩
    have hdiv_eq : n / d = e := by
      rw [← hde, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime e := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      have hpq : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
    have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hd_dvd
    by_cases hdn : d = n
    · rw [hdn]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico]
      refine ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdn⟩, hd_dvd, ?_⟩
      rwa [hdiv_eq]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hsub₁ : S₁ ⊆ n.primeFactors := mem_powerset.mp hS₁
    have hsub₂ : S₂ ⊆ n.primeFactors := mem_powerset.mp hS₂
    have hmem_sub : ∀ {A B : Finset ℕ}, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        (∏ p ∈ A, p ^ n.factorization p) = (∏ p ∈ B, p ^ n.factorization p) → A ⊆ B := by
      intro A B hA hB heq p hpA
      have hp_mem : p ∈ n.primeFactors := hA hpA
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_fac_pos : 0 < n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors hp_mem)
      have hp_dvd_pow : p ∣ p ^ n.factorization p := dvd_pow_self p hp_fac_pos.ne'
      have hp_dvd_prod : p ∣ ∏ q ∈ B, q ^ n.factorization q := by
        rw [← heq]
        exact dvd_trans hp_dvd_pow (Finset.dvd_prod_of_mem _ hpA)
      obtain ⟨q, hqB, hpq_pow⟩ := hp_pr.prime.exists_mem_finset_dvd hp_dvd_prod
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hB hqB)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpq_pow)
      rwa [hpq]
    exact Finset.Subset.antisymm (hmem_sub hsub₁ hsub₂ hEq) (hmem_sub hsub₂ hsub₁ hEq.symm)
  · intro d hd
    have hd_props : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
      rcases mem_insert.mp hd with hdn | hd'
      · rw [hdn]; exact ⟨hn_pos, dvd_refl n, by simp [Nat.div_self hn_pos]⟩
      · rw [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico] at hd'
        exact ⟨hd'.1.1, hd'.2.1, hd'.2.2⟩
    rcases hd_props with ⟨hd_pos, hd_dvd, hd_cop⟩
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hn_ne), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnd_ne : n / d ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hd_dvd
        rw [h0, mul_zero] at this
        exact hn_ne this.symm
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hnot_dvd : ¬ p ∣ n / d := by
        intro hpd
        have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hpd
        rw [hd_cop.gcd_eq_one] at h1
        exact hp_pr.not_dvd_one h1
      have hzero : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_dvd
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd_pos.ne' hnd_ne, Finsupp.add_apply, hzero, add_zero]
    calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := prod_primeFactors_pow_eq_self hd_pos.ne'

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H3 := by
  intro n hup
  have heuler := prod_primeFactors_pow_add_one_eq_two_mul hup
  have hn_pos : 0 < n := hup.2
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hpow_dvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← heuler]
    have h1 : 2 ^ (n.primeFactors.erase 2).card = ∏ _p ∈ n.primeFactors.erase 2, 2 := by
      simp
    rw [h1]
    have h2 : (∏ _p ∈ n.primeFactors.erase 2, 2) ∣
        ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hp_ne2 : p ≠ 2 := (mem_erase.mp hp).1
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
      obtain ⟨k, hk⟩ := (hp_pr.odd_of_ne_two hp_ne2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    exact dvd_trans h2 (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset 2 n.primeFactors))
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le h2n_ne).mp hpow_dvd
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn_pos.ne', padicValNat.self (by decide : 1 < 2)] at hle
  omega
