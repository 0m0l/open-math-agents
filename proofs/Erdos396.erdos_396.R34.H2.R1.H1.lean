import OMAReductions.R_Erdos396_erdos_396_R34_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34_H2_R1.H1 := by
  intro k n p hkn hp hd
  have bound (m : ℕ) (hm : m ≤ k + 1) :
      (n.descFactorial m).factorization p ≤ m * (k + 1) := by
    induction m with
    | zero => simp
    | succ i ih =>
      have hn : n - i ≠ 0 := by omega
      have hi : (n - i).factorization p < k + 1 := by
        by_contra! h
        have hd' := (hp.pow_dvd_iff_le_factorization hn).mpr h
        have hs := Nat.le_of_dvd (show 0 < n + 1 - (n - i) by omega) (Nat.dvd_sub hd hd')
        have ht : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
        omega
      have hf : n.descFactorial i ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
      rw [Nat.descFactorial_succ, Nat.factorization_mul hn hf, Finsupp.add_apply, Nat.succ_mul]
      have := ih (by omega)
      omega
  rw [pow_two]
  exact bound (k + 1) le_rfl
