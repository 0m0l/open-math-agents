import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4.H1 := by
  intro k B hk6 hB P M
  have hPpos : 0 < P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hfac_ge : k + 1 < (k + 1).factorial ^ 2 := by
    have h1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
    nlinarith
  have hMlt : k + 1 < M := lt_of_lt_of_le hfac_ge (Nat.le_mul_of_pos_right _ hPpos)
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpM
    rcases hp.dvd_mul.mp hpM with hpF | hpP
    · have hp_fac : p ∣ (k + 1).factorial := hp.dvd_of_dvd_pow hpF
      have hp_le : p ≤ k + 1 := hp.dvd_factorial.mp hp_fac
      omega
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpP
      have hq_info := Finset.mem_filter.mp hq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_info.2).mp hpq
      have hq_le : q ≤ B := (Finset.mem_Ioc.mp hq_info.1).2
      omega
  · intro t n
    have hMge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by dsimp [n]; omega
    have hdiv : (k + 1).factorial ^ 2 ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ P) _
    refine ⟨hkn, hdiv, fun p hp hkp hpB i hik hpi => ?_⟩
    by_cases hpeq : p = k + 1
    · have : Fact p.Prime := ⟨hp⟩
      have hp2_n1 : p ^ 2 ∣ n + 1 := by
        have hpf : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr (by omega)
        exact (pow_dvd_pow_of_dvd hpf 2).trans hdiv
      have hp_n1 : p ∣ n + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_n1
      have hdiff : (n + 1) - (n - i) = i + 1 := by omega
      have hp_i1 : p ∣ i + 1 := by rw [← hdiff]; exact Nat.dvd_sub hp_n1 hpi
      have hi_eq : i = k := by
        have hle := Nat.le_of_dvd (by omega) hp_i1
        omega
      subst hi_eq
      have hnot_p2 : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        have hp2_k1 : p ^ 2 ∣ i + 1 := by
          rw [show i + 1 = (n + 1) - (n - i) by omega]
          exact Nat.dvd_sub hp2_n1 hsq
        have hle := Nat.le_of_dvd (by omega) hp2_k1
        have hp2 := hp.two_le
        nlinarith
      have hv_le1 : padicValNat p (n - i) ≤ 1 := by
        by_contra! hgt
        exact hnot_p2 ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
      have hlog1 : 1 ∈ Finset.Icc 1 (Nat.log p (2 * n)) := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_log_of_pow_le hp.one_lt ?_⟩
        rw [pow_one]
        omega
      have hjump1 : 1 ≤ (2 * n) / p ^ 1 - 2 * (n / p ^ 1) := by
        rw [pow_one]
        obtain ⟨q, hq⟩ := hp_n1
        have hq_pos : 1 ≤ q := by
          by_contra! h0
          have hz : q = 0 := by omega
          rw [hz, mul_zero] at hq
          omega
        have hn_eq : n = p * (q - 1) + (p - 1) := by
          have h1 : p * (q - 1) + p = p * q := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
          have := hp.two_le
          omega
        have hdiv1 : n / p = q - 1 := by
          rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
        have h2n_eq : 2 * n = p * (2 * (q - 1) + 1) + (p - 2) := by
          have hmul : p * (2 * (q - 1) + 1) = 2 * (p * (q - 1)) + p := by ring
          have := hp.two_le
          omega
        have hdiv2 : (2 * n) / p = 2 * (q - 1) + 1 := by
          rw [h2n_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
        omega
      have hsum_ge : (2 * n) / p ^ 1 - 2 * (n / p ^ 1) ≤
          ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.single_le_sum (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j)) (fun _ _ => Nat.zero_le _) hlog1
      omega
    · have hp_mem : p ∈ (Finset.Ioc (k + 1) B).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpB⟩, hp⟩
      have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hp_mem
      have hp_n1 : p ∣ n + 1 := by rw [hn1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpP _) _
      have hdiff : (n + 1) - (n - i) = i + 1 := by omega
      have hp_i1 : p ∣ i + 1 := by rw [← hdiff]; exact Nat.dvd_sub hp_n1 hpi
      have hle := Nat.le_of_dvd (by omega) hp_i1
      omega
