import OMAStatements.S_oeis_a320410

-- Disproof of OMA.S_oeis_a320410.main via elementary bounds on the first four
-- partial quotients of t and the first two partial quotients of 4 * t.

private lemma no_hit_lt_eight {n : ℕ} (hn : n < 8) :
    ¬ ∃ k : ℕ, 0 < k ∧ n % 2 ^ (k + 3) = 2 ^ (k + 2) := by
  rintro ⟨k, hk, hmod⟩
  have hpow : 8 ≤ 2 ^ (k + 2) := by
    calc
      (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : n % 2 ^ (k + 3) ≤ n := Nat.mod_le _ _
  omega

private lemma inv_step_lo {x b : ℝ}
    (hhi : (x - 1)⁻¹ < b) (hpos_inv : 0 < (x - 1)⁻¹) :
    1 + b⁻¹ < x := by
  have h := inv_strictAnti₀ hpos_inv hhi
  rw [inv_inv] at h
  linarith

private lemma inv_step_hi {x a : ℝ} (ha : 0 < a)
    (hlo : a < (x - 1)⁻¹) :
    x < 1 + a⁻¹ := by
  have h := inv_strictAnti₀ ha hlo
  rw [inv_inv] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := by
  rintro ⟨t, hmul, _, hone⟩
  have hq0 : OMA.S_oeis_a320410.quotientAt t 0 = 1 := hone 0 (no_hit_lt_eight (by omega))
  have hq1 : OMA.S_oeis_a320410.quotientAt t 1 = 1 := hone 1 (no_hit_lt_eight (by omega))
  have hq2 : OMA.S_oeis_a320410.quotientAt t 2 = 1 := hone 2 (no_hit_lt_eight (by omega))
  have hq3 : OMA.S_oeis_a320410.quotientAt t 3 = 1 := hone 3 (no_hit_lt_eight (by omega))
  have hc1 : 1 ≤ OMA.S_oeis_a320410.complete t 1 ∧ OMA.S_oeis_a320410.complete t 1 < 2 := by
    have := Int.floor_eq_iff.mp hq1
    norm_num at this
    exact this
  have hc3 : 1 ≤ OMA.S_oeis_a320410.complete t 3 ∧ OMA.S_oeis_a320410.complete t 3 < 2 := by
    have := Int.floor_eq_iff.mp hq3
    norm_num at this
    exact this
  have heq3 : OMA.S_oeis_a320410.complete t 3 = (OMA.S_oeis_a320410.complete t 2 - 1)⁻¹ := by
    rw [OMA.S_oeis_a320410.complete]
    have hf : ⌊OMA.S_oeis_a320410.complete t 2⌋ = 1 := hq2
    rw [hf]
    norm_num
  have heq2 : OMA.S_oeis_a320410.complete t 2 = (OMA.S_oeis_a320410.complete t 1 - 1)⁻¹ := by
    rw [OMA.S_oeis_a320410.complete]
    have hf : ⌊OMA.S_oeis_a320410.complete t 1⌋ = 1 := hq1
    rw [hf]
    norm_num
  have heq1 : OMA.S_oeis_a320410.complete t 1 = (t - 1)⁻¹ := by
    rw [OMA.S_oeis_a320410.complete]
    have hf : ⌊OMA.S_oeis_a320410.complete t 0⌋ = 1 := hq0
    rw [hf, OMA.S_oeis_a320410.complete]
    norm_num
  have hc2_lo : (3 / 2 : ℝ) < OMA.S_oeis_a320410.complete t 2 := by
    have h := inv_step_lo (x := OMA.S_oeis_a320410.complete t 2) (b := 2)
      (by rw [← heq3]; exact hc3.2) (by rw [← heq3]; linarith [hc3.1])
    linarith
  have hc1_hi : OMA.S_oeis_a320410.complete t 1 < 5 / 3 := by
    have h := inv_step_hi (x := OMA.S_oeis_a320410.complete t 1) (a := 3 / 2)
      (by norm_num) (by rw [← heq2]; exact hc2_lo)
    linarith
  have ht_lo : (8 / 5 : ℝ) < t := by
    have h := inv_step_lo (x := t) (b := 5 / 3)
      (by rw [← heq1]; exact hc1_hi) (by rw [← heq1]; linarith [hc1.1])
    linarith
  have h4q0 : OMA.S_oeis_a320410.quotientAt (4 * t) 0 = 6 := by
    rw [hmul 0, hq0]
    norm_num
  have h4q1 : OMA.S_oeis_a320410.quotientAt (4 * t) 1 = 6 := by
    rw [hmul 1, hq1]
    norm_num
  have h4c1 : OMA.S_oeis_a320410.complete (4 * t) 1 = (4 * t - 6)⁻¹ := by
    rw [OMA.S_oeis_a320410.complete]
    have hf : ⌊OMA.S_oeis_a320410.complete (4 * t) 0⌋ = 6 := h4q0
    rw [hf, OMA.S_oeis_a320410.complete]
    norm_num
  have h4c1_ge : (6 : ℝ) ≤ OMA.S_oeis_a320410.complete (4 * t) 1 := by
    have := (Int.floor_eq_iff.mp h4q1).1
    norm_num at this
    exact this
  have h4c1_lt : (4 * t - 6)⁻¹ < 5 / 2 := by
    have hpos : (2 / 5 : ℝ) < 4 * t - 6 := by linarith
    have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2 / 5) hpos
    linarith
  rw [h4c1] at h4c1_ge
  linarith
