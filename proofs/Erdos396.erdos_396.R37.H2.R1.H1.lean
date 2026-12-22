import OMAReductions.R_Erdos396_erdos_396_R37_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R37_H2_R1.H1 := by
  intro k n p hn hp _ hd
  have pad (i : ℕ) (hi : i ≤ k + 1) : n % p ^ i + 1 = p ^ i := by
    have h := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p hi) hd)
    rw [← Nat.mod_add_mod] at h
    have ht := Nat.mod_lt n (pow_pos hp.pos i)
    by_cases hl : n % p ^ i + 1 < p ^ i
    · rw [Nat.mod_eq_of_lt hl] at h
      exact (Nat.succ_ne_zero _ h).elim
    omega
  have large : k + 1 < p ^ (k + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
  have noCarry : (n.choose (k + 1)).factorization p = 0 := by
    rw [Nat.factorization_choose (k := k + 1) hp hn (Nat.lt_succ_self _), card_eq_zero,
      filter_eq_empty_iff]
    intro i _ hb
    have ht := Nat.mod_lt (k + 1) (pow_pos hp.pos i)
    have hu := Nat.mod_lt (n - (k + 1)) (pow_pos hp.pos i)
    have eq := Nat.add_mod (k + 1) (n - (k + 1)) (p ^ i)
    rw [Nat.add_sub_of_le hn, Nat.mod_eq_sub_mod hb,
      Nat.mod_eq_of_lt (by omega :
        (k + 1) % p ^ i + (n - (k + 1)) % p ^ i - p ^ i < p ^ i)] at eq
    rcases le_total i (k + 1) with hi | hi
    · have := pad i hi
      omega
    have h := pad (k + 1) le_rfl
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)] at h
    have := Nat.mod_le (n % p ^ i) (p ^ (k + 1))
    have := Nat.mod_le (k + 1) (p ^ i)
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne',
    Finsupp.add_apply, noCarry, add_zero]
  refine (Nat.factorization_factorial_le_div_pred hp _).trans ((Nat.div_le_self _ _).trans ?_)
  have hc : (Ico 1 (k + 1 + 1)).card = k + 1 := by simp
  apply le_trans hc.ge
  apply card_le_card
  intro i hi
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  have hi : i ≤ k + 1 := Nat.le_of_lt_succ hu
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, Nat.lt_succ_of_le ?_⟩, ?_⟩
  · apply (Nat.le_log_iff_pow_le hp.one_lt (by omega : n + n ≠ 0)).mpr
    exact le_trans (Nat.le_of_dvd (by omega) (dvd_trans (pow_dvd_pow p hi) hd)) (by omega)
  · have := pad i hi
    have hpow := hp.two_le.trans (Nat.le_self_pow (by omega : i ≠ 0) p)
    omega
