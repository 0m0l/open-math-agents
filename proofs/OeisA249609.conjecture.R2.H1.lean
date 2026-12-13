import OMAReductions.R_OeisA249609_conjecture_R2

-- Step OeisA249609.conjecture.R2.H1: hypothesis H1 of reduction OeisA249609.conjecture.R2
-- Credit: attempt 2026-12-05
-- H1 := ∀ e d : ℕ, 0 < d → 2 * d - 1 < 2 ^ e → d * (d - 1) < 2 ^ e →
--   (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 =
--     2 + (Nat.digits 2 (d - 1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1
--
-- Proof idea: with n = 2^e + d, C(n,2) = n(n-1)/2 splits into three
-- non-overlapping binary blocks,
--   C(2^e + d, 2) = 2^{2e-1} + 2^{e-1} * (2d-1) + C(d,2),
-- the top block contributing one 1-bit, the middle block popcount(2d-1) =
-- popcount(d-1) + 1, the low block popcount(C(d,2)).

-- Padded digit concatenation, as used in OeisA249609.conjecture.R1.H2.R1.H1.R1
-- (copied here: it is `private` in the reduction file).
private lemma count_ones_append (high k low : ℕ) (hlow : low < 2 ^ k) :
    (Nat.digits 2 (high * 2 ^ k + low)).count 1 =
      (Nat.digits 2 high).count 1 + (Nat.digits 2 low).count 1 := by
  by_cases hhigh : high = 0
  · simp [hhigh]
  have hlen := (Nat.digits_length_le_iff (by norm_num : 1 < (2 : ℕ)) low).mpr hlow
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
    (k := k - (Nat.digits 2 low).length) (by norm_num) (Nat.pos_of_ne_zero hhigh)
  rw [Nat.add_sub_of_le hlen] at h
  rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
  simp [List.count_replicate, Nat.add_comm]

private lemma popcount_two_mul_add_one (m : ℕ) :
    (Nat.digits 2 (2 * m + 1)).count 1 = 1 + (Nat.digits 2 m).count 1 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have h : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by norm_num) (by omega), hmod, hdiv]
  rw [h]
  have hcount : (1 :: Nat.digits 2 m).count 1 = (Nat.digits 2 m).count 1 + 1 := by simp
  omega

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := by
  intro e d hd h1 h2
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at h1
    omega
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero he0
  -- Write d = m + 1 so that no truncated subtraction remains.
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m1] at h1
  simp only [Nat.add_sub_cancel] at h2 ⊢
  -- Now: h1 : 2 * m + 1 < 2 ^ (e' + 1), h2 : (m + 1) * m < 2 ^ (e' + 1),
  -- goal: popcount (C(2^(e'+1) + (m+1), 2)) = 2 + popcount m + popcount (C(m+1, 2)).
  have hpow : 2 ^ (e' + 1) = 2 ^ e' * 2 := pow_succ 2 e'
  -- 2 ∣ (m + 1) * m: a product of two consecutive numbers is even.
  have hdvd : 2 ∣ (m + 1) * m := by
    rcases Nat.even_or_odd (m + 1) with h | h
    · obtain ⟨r, hr⟩ := h
      have h2d : 2 ∣ m + 1 := ⟨r, by rw [hr]; ring⟩
      exact h2d.mul_right _
    · obtain ⟨r, hr⟩ := h
      have h2 : m + 1 - 1 = 2 * r := by omega
      rw [Nat.add_sub_cancel] at h2
      exact ⟨(m + 1) * r, by rw [h2]; ring⟩
  have hdvd_n : 2 ∣ (2 ^ (e' + 1) + (m + 1)) * (2 ^ (e' + 1) + m) := by
    rcases Nat.even_or_odd (2 ^ (e' + 1) + (m + 1)) with h | h
    · obtain ⟨r, hr⟩ := h
      have h2d : 2 ∣ 2 ^ (e' + 1) + (m + 1) := ⟨r, by rw [hr]; ring⟩
      exact h2d.mul_right _
    · obtain ⟨r, hr⟩ := h
      have h2' : 2 ^ (e' + 1) + m = 2 * r := by omega
      exact ⟨(2 ^ (e' + 1) + (m + 1)) * r, by rw [h2']; ring⟩
  -- The key identity: (2^e + d) choose 2 splits into three non-overlapping blocks.
  have key : (2 ^ (e' + 1) + (m + 1)) * (2 ^ (e' + 1) + m)
      = 2 * ((2 ^ (e' + 1) + (2 * m + 1)) * 2 ^ e' + (m + 1).choose 2) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2d : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hdvd
    rw [hpow]
    conv_rhs => rw [mul_add, h2d]
    ring
  have hC : (2 ^ (e' + 1) + (m + 1)).choose 2
      = (2 ^ (e' + 1) + (2 * m + 1)) * 2 ^ e' + (m + 1).choose 2 := by
    have h2 : 2 * (2 ^ (e' + 1) + (m + 1)).choose 2
        = (2 ^ (e' + 1) + (m + 1)) * (2 ^ (e' + 1) + m) := by
      have hsub : 2 ^ (e' + 1) + (m + 1) - 1 = 2 ^ (e' + 1) + m := by omega
      rw [Nat.choose_two_right, hsub]
      exact Nat.mul_div_cancel' hdvd_n
    omega
  have hlow : (m + 1).choose 2 < 2 ^ e' := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  have hstep1 : (Nat.digits 2 ((2 ^ (e' + 1) + (m + 1)).choose 2)).count 1
      = (Nat.digits 2 (2 ^ (e' + 1) + (2 * m + 1))).count 1
        + (Nat.digits 2 ((m + 1).choose 2)).count 1 := by
    rw [hC]
    exact count_ones_append (2 ^ (e' + 1) + (2 * m + 1)) e' ((m + 1).choose 2) hlow
  have hstep2 : (Nat.digits 2 (2 ^ (e' + 1) + (2 * m + 1))).count 1
      = 1 + (Nat.digits 2 (2 * m + 1)).count 1 := by
    have h := count_ones_append 1 (e' + 1) (2 * m + 1) h1
    have h1d : (Nat.digits 2 1).count 1 = 1 := rfl
    rw [Nat.one_mul, h1d] at h
    exact h
  have hstep3 : (Nat.digits 2 (2 * m + 1)).count 1
      = 1 + (Nat.digits 2 m).count 1 :=
    popcount_two_mul_add_one m
  rw [hstep1, hstep2, hstep3]
  omega
