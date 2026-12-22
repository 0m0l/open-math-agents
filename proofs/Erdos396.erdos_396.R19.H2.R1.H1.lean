import OMAReductions.R_Erdos396_erdos_396_R19_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R19_H2_R1.H1 := by
  intro m n p hmn hp hmp
  induction m with
  | zero =>
    simp [hp.ne_one]
  | succ m ih =>
    have hm : m ≤ n := by omega
    have hn : n - m ≠ 0 := by omega
    have residue (q : ℕ) (hq : m < q) (hd : q ∣ n - m) : n % q = m := by
      calc
        n % q = (n - m + m) % q := by rw [Nat.sub_add_cancel hm]
        _ = m := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt hq]
    specialize ih hm (by omega)
    rw [Nat.descFactorial_succ, Nat.factorization_mul hn (Nat.descFactorial_pos.mpr hm).ne',
      Finsupp.add_apply]
    intro hd
    by_cases h : p ∣ n - m
    · have hr := residue p (by omega) h
      have hprev : ¬ p ∣ n.descFactorial m := by
        intro hd'
        have := (ih hd').1
        omega
      refine ⟨by omega, fun hs => ?_⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hprev, add_zero]
      by_contra! hlarge
      have hd2 := (hp.pow_dvd_iff_le_factorization hn).mpr (show
          2 ≤ (n - m).factorization p by omega)
      have := residue (p ^ 2) (by nlinarith) hd2
      omega
    · obtain ⟨hr, hb⟩ := ih ((hp.dvd_mul.mp hd).resolve_left h)
      rw [Nat.factorization_eq_zero_of_not_dvd h, zero_add]
      exact ⟨by omega, fun hs => hb (by omega)⟩
