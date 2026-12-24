import OMAReductions.R_Erdos396_erdos_396_R51_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R51.H2.R2.H2
-- Credit: @chenyangsu

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51_H2_R2.H2 := by
  intro k n p hkn hp h2kp h2np2
  have hpos : n.descFactorial (k + 1) ≠ 0 :=
    (Nat.descFactorial_pos.mpr (Nat.succ_le_of_lt hkn)).ne'
  constructor
  · intro hle hdvd
    have hfac_pos : 1 ≤ (n.descFactorial (k + 1)).factorization p := by
      have hne : (n.descFactorial (k + 1)).factorization p ≠ 0 := by
        rw [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors]
        exact ⟨hp, hdvd, hpos⟩
      omega
    rw [Nat.descFactorial_eq_prod_range] at hdvd
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    have hip : i < p := by omega
    have hnmod : n % p = i := by
      obtain ⟨q, hq⟩ := hpi
      have hni : n = p * q + i := by omega
      rw [hni, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
    have hempty :
        ((Ico 1 (Nat.log p (n + n) + 1)).filter
          (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hlog : Nat.log p (n + n) < 2 :=
        Nat.log_lt_of_lt_pow (by omega) h2np2
      have hj1 : j = 1 := by omega
      subst hj1
      simp only [pow_one, hnmod]
      omega
    rw [hempty, Finset.card_empty] at hle
    omega
  · intro hndvd
    have hzero : (n.descFactorial (k + 1)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hzero]
    exact Nat.zero_le _
