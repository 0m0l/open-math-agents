import OMAReductions.R_Erdos396_erdos_396_R32_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R32_H2_R1.H1 := by
  intro k B n hk hn hfac p hp hpB
  have step (i : ℕ) (hi : i < B) :
      (n - i).factorization p = (i + 1).factorization p := by
    let e := (i + 1).factorization p
    have hd : p ^ e ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr le_rfl
    have extra : p ^ (e + 1) ∣ n + 1 := by
      apply dvd_trans _ hfac
      rw [pow_succ, sq]
      exact Nat.mul_dvd_mul (dvd_trans hd (Nat.dvd_factorial (by omega) hi))
        (Nat.dvd_factorial hp.pos hpB)
    have sum : n - i + (i + 1) = n + 1 := by omega
    rw [← sum] at extra
    have nz : n - i ≠ 0 := by omega
    apply le_antisymm
    · by_contra! h
      have hx : p ^ (e + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization nz).mpr h
      have bad := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp
        ((Nat.dvd_add_iff_right hx).mpr extra)
      exact Nat.not_succ_le_self e bad
    · apply (hp.pow_dvd_iff_le_factorization nz).mp
      exact (Nat.dvd_add_iff_left hd).mpr (dvd_trans (pow_dvd_pow p (Nat.le_succ e)) extra)
  suffices aux : ∀ m : ℕ, m ≤ B →
      (n.descFactorial m).factorization p = m.factorial.factorization p from
    aux (k + 1) hk
  intro m
  induction m with
  | zero => simp
  | succ i ih =>
    intro hi
    have nz : n.descFactorial i ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul (by omega) nz,
      Nat.factorization_mul (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i),
      Finsupp.add_apply, Finsupp.add_apply, step i hi, ih (by omega)]
