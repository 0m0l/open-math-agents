import OMAStatements.S_oeis_a118740

-- Robert Israel's bounded-orbit argument (OEIS A118739, cf. PR #66796).
-- A leading digit past the previous decade can only be one.
open OMA.S_oeis_a118740

lemma key (b x : ℕ) (hx : x < 11 * 10 ^ b) : rotate x < 10 * 10 ^ b := by
  rcases x.eq_zero_or_pos with rfl | h0
  · simp [rotate]
  have h := Nat.pow_log_le_self 10 h0.ne'
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  rw [pow_succ'] at u
  simp only [rotate]
  rcases le_or_gt (Nat.log 10 x) b with e | e
  · have := Nat.pow_le_pow_right (by decide : 0 < 10) e
    have := Nat.mod_lt x (by positivity : 0 < 10 ^ Nat.log 10 x)
    have := (Nat.div_lt_iff_lt_mul (by positivity)).2 u
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 10) e
    rw [pow_succ] at this
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118740.main := by
  intro n hn
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  have bound (k) : L n k < 11 * 10 ^ (Nat.log 10 n + 1) := by
    induction k with
    | zero => rw [L]; omega
    | succ k ih => have := key _ _ ih; rw [L]; omega
  obtain ⟨i,j,h,e⟩ := (Set.finite_lt_nat _).exists_lt_map_eq_of_forall_mem
    (f := L n) bound
  refine ⟨i,j-i, by omega, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa [Nat.add_sub_of_le h.le] using e.symm
  | succ k _ ih => rw [Nat.succ_add, L, L, ih]

