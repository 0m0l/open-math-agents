import OMAReductions.R_Erdos396_erdos_396_R40_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40_H2_R1.H1 := by
  intro m n p _ hmn hp hd
  have hpow : m < p ^ m :=
    m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le m)
  have bound : ∀ k : ℕ, k ≤ m → (n.descFactorial k).factorization p ≤ k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hn : n - k ≠ 0 := by omega
      have hfac : (n - k).factorization p < m := by
        by_contra! h
        have hd' := (hp.pow_dvd_iff_le_factorization hn).mpr h
        have hsmall : p ^ m ∣ k + 1 := by
          rw [show k + 1 = n + 1 - (n - k) by omega]
          exact Nat.dvd_sub hd hd'
        exact (hk.trans_lt hpow).not_ge (Nat.le_of_dvd (by omega) hsmall)
      rw [Nat.descFactorial_succ, Nat.factorization_mul hn
        (Nat.descFactorial_pos.mpr (show k ≤ n by omega)).ne',
        Finsupp.add_apply, Nat.succ_mul, Nat.add_comm (k * m)]
      exact Nat.add_le_add hfac.le (ih (by omega))
  exact bound m le_rfl
