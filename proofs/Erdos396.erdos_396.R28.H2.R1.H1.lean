import OMAReductions.R_Erdos396_erdos_396_R28_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R28_H2_R1.H1 := by
  intro m n p _ hn hp _ hd
  have big : m < p ^ m :=
    m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le m)
  have bound (k : ℕ) (hk : k ≤ m) :
      (n.descFactorial k).factorization p ≤ k.factorial.factorization p := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pos : 0 < n - k := by omega
      have term : (n - k).factorization p ≤ (k + 1).factorization p := by
        let e := min ((n - k).factorization p) m
        have d : p ^ e ∣ k + 1 := by
          have a : p ^ e ∣ n + 1 := dvd_trans (pow_dvd_pow p (min_le_right _ _)) hd
          have b : p ^ e ∣ n - k :=
            (hp.pow_dvd_iff_le_factorization pos.ne').mpr (min_le_left _ _)
          rw [show k + 1 = n + 1 - (n - k) by omega]
          exact Nat.dvd_sub a b
        have small : e < m := by
          by_contra! h
          exact big.not_ge ((Nat.pow_le_pow_right hp.pos h).trans
            ((Nat.le_of_dvd (by omega) d).trans hk))
        have he : e = (n - k).factorization p := by unfold e at *; omega
        rw [he] at d
        exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mp d
      rw [Nat.descFactorial_succ, Nat.factorial_succ,
        Nat.factorization_mul pos.ne' (Nat.descFactorial_pos.mpr (by omega)).ne',
        Nat.factorization_mul (Nat.succ_ne_zero k) k.factorial_ne_zero,
        Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_le_add term (ih (by omega))
  exact (bound m le_rfl).trans
    ((Nat.factorization_factorial_le_div_pred hp m).trans (Nat.div_le_self _ _))
