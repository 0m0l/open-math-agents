import OMAReductions.R_Erdos396_erdos_396_R51_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R51.H2.R2.H1
-- Credit: @chenyangsu

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51_H2_R2.H1 := by
  intro k n i p hkn hik hp h2kp hpi
  set m := n - i with hm_def
  have hmi : m + i = n := Nat.sub_add_cancel (by omega)
  have hdesc_eq : (n.descFactorial (k + 1)).factorization p = m.factorization p := by
    rw [Nat.descFactorial_eq_prod_range]
    rw [Nat.factorization_prod (fun j hj => by
      have := Finset.mem_range.mp hj; omega)]
    rw [Finsupp.finsetSum_apply]
    have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      have hndvd : ¬ p ∣ n - j := by
        intro hpj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hsub : (n - j) - (n - i) = i - j := by omega
          have hd : p ∣ i - j := by rw [← hsub]; exact Nat.dvd_sub hpj hpi
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · have hsub : (n - i) - (n - j) = j - i := by omega
          have hd : p ∣ j - i := by rw [← hsub]; exact Nat.dvd_sub hpi hpj
          have hle := Nat.le_of_dvd (by omega) hd
          omega
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    · intro hnot; exact (hnot hi_mem).elim
  have hbinom_eq : n.centralBinom.factorization p = m.centralBinom.factorization p := by
    let b := Nat.log p (n + n) + 1
    have hbn : Nat.log p (n + n) < b := Nat.lt_succ_self _
    have hbm : Nat.log p (m + m) < b :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hbn]
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hbm]
    congr 1
    apply Finset.filter_congr
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
    have hp_dvd_mmod : p ∣ m % p ^ j := (Nat.dvd_mod_iff hp_dvd_pj).mpr hpi
    have hpj_pos : 0 < p ^ j := Nat.pow_pos hp.pos
    have hmmod_lt : m % p ^ j < p ^ j := Nat.mod_lt m hpj_pos
    have hmmod_plus_p : m % p ^ j + p ≤ p ^ j := by
      obtain ⟨q, hq⟩ := hp_dvd_mmod
      obtain ⟨r, hr⟩ := hp_dvd_pj
      have hqr : q < r := by nlinarith
      nlinarith
    have hnmod : n % p ^ j = m % p ^ j + i := by
      have hsplit : n = p ^ j * (m / p ^ j) + (m % p ^ j + i) := by
        have hdiv := Nat.div_add_mod m (p ^ j)
        omega
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hnmod]
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have hp_dvd_sum : p ∣ m % p ^ j + m % p ^ j := dvd_add hp_dvd_mmod hp_dvd_mmod
      obtain ⟨q, hq⟩ := hp_dvd_sum
      obtain ⟨r, hr⟩ := hp_dvd_pj
      have hqr : q < r := by nlinarith
      have hgap : m % p ^ j + m % p ^ j + p ≤ p ^ j := by nlinarith
      omega
    · intro hle
      omega
  rw [hdesc_eq, hbinom_eq]
