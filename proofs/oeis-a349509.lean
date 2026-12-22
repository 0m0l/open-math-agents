import OMAStatements.S_oeis_a349509

theorem OMA.solution : type_of% @OMA.S_oeis_a349509.main := by
  rintro (_ | m) h
  · omega
  obtain ⟨j, hj⟩ : ∃ j, (m + 1) ^ 3 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have h := Nat.choose_succ_right_eq (j + 3 * (2 * m ^ 2 + 2 * m + 1)) j
  rw [Nat.add_sub_cancel_left, ← hj] at h
  obtain ⟨t, ht⟩ := (Nat.Coprime.pow_left 3 ((Nat.coprime_add_mul_left_right (m + 1) 1 (2 * m)).2
    (Nat.coprime_one_right _))).dvd_of_dvd_mul_right (Dvd.intro_left _ (h.trans (by ring)) :
      (m + 1) ^ 3 ∣ 3 * (j + 3 * (2 * m ^ 2 + 2 * m + 1)).choose j * (1 + (m + 1) * (2 * m)))
  have e : (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 2 - 6 * (m + 1) = j + 3 * (2 * m ^ 2 + 2 * m + 1) := by
    have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  unfold OMA.S_oeis_a349509.a
  rw [e, show (m + 1) ^ 3 - 1 = j by omega]
  refine (Nat.dvd_prime Nat.prime_three).1 ?_
  convert Int.natCast_dvd_natCast.1 (Rat.den_dvd t 3) using 2
  rw [Rat.divInt_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
  norm_cast
  linarith
