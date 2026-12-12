import OMAReductions.R_Erdos396_erdos_396_R29_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R29_H2_R1.H1 := by
  intro k n p hn hp _ hd
  have low (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ k + 1) :
      n % p ^ i + 1 = p ^ i := by
    have ht : 1 < p ^ i := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hm := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p hu).trans hd)
    rw [Nat.add_mod, Nat.mod_eq_of_lt ht] at hm
    have := Nat.mod_lt n (show 0 < p ^ i by omega)
    by_contra h
    rw [Nat.mod_eq_of_lt (by omega : n % p ^ i + 1 < p ^ i)] at hm
    exact Nat.succ_ne_zero _ hm
  have hz : (n.choose (k+1)).factorization p = 0 := by
    rw [Nat.factorization_choose hp hn (Nat.lt_succ_self _), Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
    have hlt := OMA.R_Erdos396_erdos_396_R29_H2_R1.carry (k+1) n (p^i) hn
      (pow_pos hp.pos _) hc
    by_cases hu : i ≤ k+1
    · have := low i (Finset.mem_Ico.mp hi).1 hu
      have := Nat.mod_lt (k+1) (pow_pos hp.pos i)
      omega
    · have hm := Nat.mod_le (n % p^i) (p^(k+1))
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : k+1 ≤ i))] at hm
      have := low (k+1) (by omega) le_rfl
      have := (show k+1 < 2^(k+1) from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le (k+1))
      have := Nat.mod_le (k+1) (p^i)
      omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne', Finsupp.add_apply, hz, add_zero]
  apply (Nat.factorization_factorial_le_div_pred hp (k+1)).trans
  apply (Nat.div_le_self _ _).trans
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
    (show Nat.log p (n+n) < Nat.log p (n+n) + k + 2 by omega)]
  have hcard : (Finset.Ico 1 (k+2)).card = k+1 := by rw [Nat.card_Ico]; omega
  apply hcard.ge.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  have := low i hl (by omega)
  have : 2 ≤ p ^ i := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl, by omega⟩, by omega⟩
