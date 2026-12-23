import OMAReductions.R_Erdos396_erdos_396_R31_H2_R1

open Nat Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R31_H2_R1.H1 := by
  intro m n p hm hp hpm hd
  have hd' : p ^ (m + 1) ∣ n + 1 :=
    dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpm) _) hd
  have last : ∀ i : ℕ, i ≤ m + 1 → n % p ^ i + 1 = p ^ i := by
    intro i hi
    have h := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p hi) hd')
    have hl := Nat.mod_lt n (pow_pos hp.pos i)
    by_contra hn
    have he : (n % p ^ i + 1) % p ^ i = 0 := by
      rw [Nat.mod_add_mod]
      exact h
    rw [Nat.mod_eq_of_lt (show n % p ^ i + 1 < p ^ i by omega)] at he
    exact Nat.succ_ne_zero _ he
  have big : m < p ^ (m + 1) := by
    have := (m + 1).lt_pow_self hp.one_lt
    omega
  let b := log p (n + n) + m + 2
  have hb : log p (n + n) < b := by unfold b; omega
  have zero : (n.choose m).factorization p = 0 := by
    rw [Nat.factorization_choose hp hm ((Nat.log_mono_right (by omega : n ≤ n + n)).trans_lt hb),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hc
    by_cases hi : i ≤ m + 1
    · have he := last i hi
      have hq := pow_pos hp.pos i
      have ha := Nat.mod_lt m hq
      have ht := Nat.mod_lt (n - m) hq
      have hr : n % p ^ i = (m % p ^ i + (n - m) % p ^ i) % p ^ i := by
        rw [← Nat.add_mod, Nat.add_sub_of_le hm]
      rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (show m % p ^ i + (n - m) % p ^ i - p ^ i < p ^ i by omega)] at hr
      omega
    · have hq := big.trans_le (Nat.pow_le_pow_right hp.pos (lt_of_not_ge hi).le)
      have hl := (OMA.R_Erdos396_erdos_396_R31_H2_R1.borrow m n _ hm hq).mp hc
      have he := last (m + 1) le_rfl
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (lt_of_not_ge hi).le),
        Nat.mod_eq_of_lt (hl.trans big)] at he
      omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne',
    Finsupp.add_apply, zero, add_zero, Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb]
  have bound := (Nat.factorization_factorial_le_div_pred hp m).trans (Nat.div_le_self _ _)
  apply le_trans (b := #(Ico 1 (m + 2)))
  · rw [Nat.card_Ico]
    omega
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hi₁, by unfold b; omega⟩, ?_⟩
  have he := last i (by omega)
  have hl := hp.two_le.trans (Nat.le_self_pow (by omega : i ≠ 0) p)
  omega
