import OMAReductions.R_Erdos396_erdos_396_R51_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51_H2_R1.H1 := by
  intro n w p hwn hp hwp hs
  by_cases hd : p ∣ n.descFactorial w
  · rw [Nat.descFactorial_eq_prod_range] at hd ⊢
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hlt := mem_range.mp hi
    have hn : ∀ j ∈ range w, n - j ≠ 0 := by
      intro j hj
      have := mem_range.mp hj
      omega
    rw [Nat.factorization_prod_apply hn, sum_eq_single_of_mem i hi]
    · apply Nat.le_of_lt_succ
      exact lt_of_not_ge fun h => hs i hlt ((hp.pow_dvd_iff_le_factorization (hn i hi)).mpr h)
    · intro j hj hji
      have hjw := mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpj
      rcases lt_or_gt_of_ne hji with h | h
      · have := Nat.le_of_dvd (by omega : 0 < (n - j) - (n - i)) (Nat.dvd_sub hpj hpi)
        omega
      · have := Nat.le_of_dvd (by omega : 0 < (n - i) - (n - j)) (Nat.dvd_sub hpi hpj)
        omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
