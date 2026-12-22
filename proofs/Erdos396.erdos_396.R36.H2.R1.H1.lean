import OMAReductions.R_Erdos396_erdos_396_R36_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R36_H2_R1.H1 := by
  intro k n hn hprog p hp hpk
  have hd : p^(k+1) ∣ n+1 :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) _).trans hprog
  have bound : ∀ m : ℕ, m ≤ k+1 →
      (n.descFactorial m).factorization p ≤ m.factorial.factorization p := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hnz : n-m ≠ 0 := by omega
      rw [Nat.descFactorial_succ, Nat.factorial_succ,
        Nat.factorization_mul hnz (Nat.descFactorial_pos.mpr (by omega : m ≤ n)).ne',
        Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_pos m).ne',
        Finsupp.add_apply, Finsupp.add_apply]
      refine Nat.add_le_add ?_ (ih (by omega))
      let a := (n-m).factorization p
      have ha : p^a ∣ n-m := (hp.pow_dvd_iff_le_factorization hnz).mpr le_rfl
      have sub : ∀ j : ℕ, j ≤ k+1 → j ≤ a → p^j ∣ m+1 := by
        intro j hj hja
        have h := Nat.dvd_sub ((pow_dvd_pow p hj).trans hd)
          ((pow_dvd_pow p hja).trans ha)
        rwa [show n+1-(n-m) = m+1 by omega] at h
      have hlt : a < k+1 := by
        by_contra! h
        have := Nat.le_of_dvd (Nat.succ_pos m) (sub _ le_rfl h)
        have hpow : k+1 < p^(k+1) := Nat.lt_pow_self hp.one_lt
        omega
      exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mp (sub a hlt.le le_rfl)
  refine (bound _ le_rfl).trans ((Nat.factorization_factorial_le_div_pred hp _).trans
    ((Nat.div_le_self _ _).trans ?_))
  unfold Nat.centralBinom
  rw [two_mul, Nat.factorization_choose' hp
    (show Nat.log p (n+n) < Nat.log p (n+n) + k + 2 by omega)]
  have hc : (Ico 1 (k+2)).card = k+1 := by rw [Nat.card_Ico]; omega
  rw [← hc]
  apply card_le_card
  intro j hj
  rw [mem_Ico] at hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj.1, by omega⟩, ?_⟩
  have hq : 1 < p^j := one_lt_pow₀ hp.one_lt (by omega)
  have hz := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : j ≤ k+1)).trans hd)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq] at hz
  change p^j ≤ n % p^j + n % p^j
  by_contra! h
  rw [Nat.mod_eq_of_lt (by omega : n % p^j + 1 < p^j)] at hz
  exact Nat.succ_ne_zero _ hz
