import OMAReductions.R_mo_363011_R1_H2_R1_H2_R1_H2_R1

private lemma exp_degree7 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Real.exp x -
        (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
          x ^ 7 / 5040)| ≤
      x ^ 8 / 35840 := by
  have h := Real.exp_bound (x := x) (n := 8) (by simpa [abs_of_nonneg hx] using hx')
    (by decide)
  rw [show (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 / 5040 by
        norm_num [Finset.sum_range_succ, Nat.factorial]] at h
  rw [abs_of_nonneg hx] at h
  norm_num [Nat.factorial] at h
  linarith

private lemma exp_lo_of_deg7 {x c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : c < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 - x ^ 8 / 35840) : c < Real.exp x := by
  have h := (abs_le.mp (exp_degree7 x hx hx')).1
  linarith

private lemma exp_hi_of_deg7 {x c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 35840 < c) : Real.exp x < c := by
  have h := (abs_le.mp (exp_degree7 x hx hx')).2
  linarith

private lemma omega_bounds_100 (w : ℝ) (hw : 0 < w) (he : w * Real.exp w = 1) :
    (28357 : ℝ) / 50000 < w ∧ w < 11343 / 20000 := by
  have he_lo : Real.exp ((28357 : ℝ) / 50000) < 50000 / 28357 :=
    exp_hi_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  have he_hi : (20000 : ℝ) / 11343 < Real.exp ((11343 : ℝ) / 20000) :=
    exp_lo_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  have ha : (28357 : ℝ) / 50000 * Real.exp ((28357 : ℝ) / 50000) < 1 := by linarith
  have hb : (1 : ℝ) < (11343 : ℝ) / 20000 * Real.exp ((11343 : ℝ) / 20000) := by linarith
  constructor
  · rcases le_or_gt w (28357 / 50000) with hn | hlt
    · have hmul : w * Real.exp w ≤ (28357 / 50000) * Real.exp ((28357 : ℝ) / 50000) :=
        mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_pos w).le (by norm_num)
      linarith
    · exact hlt
  · rcases le_or_gt (11343 / 20000) w with hn | hlt
    · have hmul : (11343 / 20000) * Real.exp ((11343 : ℝ) / 20000) ≤ w * Real.exp w :=
        mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_pos _).le hw.le
      linarith
    · exact hlt

private lemma exp_gap_100 (w : ℝ) (ha : (28357 : ℝ) / 50000 < w) (hb : w < 11343 / 20000) :
    (16 : ℝ) / 39 < Real.exp (-(Real.pi * w) / 2) ∧
      Real.exp (-(Real.pi * w) / 2) < 39 / 95 := by
  have hp_lo : (3141592 : ℝ) / 1000000 < Real.pi := by linarith [Real.pi_gt_d6]
  have hp_hi : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hm_lo : (44543 : ℝ) / 50000 < Real.pi * w / 2 := by
    have hmul : (3141592 : ℝ) / 1000000 * (28357 / 50000) < Real.pi * w :=
      mul_lt_mul hp_lo ha.le (by norm_num) (by linarith)
    linarith
  have hm_hi : Real.pi * w / 2 < (11136 : ℝ) / 12500 := by
    have hmul : Real.pi * w < (3141593 : ℝ) / 1000000 * (11343 / 20000) :=
      mul_lt_mul hp_hi hb.le (by linarith) (by norm_num)
    linarith
  have he_lo : (95 : ℝ) / 39 < Real.exp ((44543 : ℝ) / 50000) :=
    exp_lo_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  have he_hi : Real.exp ((11136 : ℝ) / 12500) < (39 : ℝ) / 16 :=
    exp_hi_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  have h1 : (95 : ℝ) / 39 < Real.exp (Real.pi * w / 2) :=
    he_lo.trans (Real.exp_lt_exp.mpr hm_lo)
  have h2 : Real.exp (Real.pi * w / 2) < (39 : ℝ) / 16 :=
    (Real.exp_lt_exp.mpr hm_hi).trans he_hi
  have hneg : -(Real.pi * w) / 2 = -(Real.pi * w / 2) := by ring
  constructor
  · rw [hneg, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  · rw [hneg, Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith

private lemma rpow_gap_100 (w : ℝ) (ha : (28357 : ℝ) / 50000 < w) (hb : w < 11343 / 20000) :
    (40 : ℝ) / 27 < Real.rpow 2 w ∧ Real.rpow 2 w < 123 / 83 := by
  have hl_lo : (693147 : ℝ) / 1000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl_hi : Real.log 2 < (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  have hm_lo : (39311 : ℝ) / 100000 < Real.log 2 * w := by
    have hmul : (693147 : ℝ) / 1000000 * (28357 / 50000) < Real.log 2 * w :=
      mul_lt_mul hl_lo ha.le (by norm_num) (by linarith)
    linarith
  have hm_hi : Real.log 2 * w < (39313 : ℝ) / 100000 := by
    have hmul : Real.log 2 * w < (693148 : ℝ) / 1000000 * (11343 / 20000) :=
      mul_lt_mul hl_hi hb.le (by linarith) (by norm_num)
    linarith
  have he_lo : (40 : ℝ) / 27 < Real.exp ((39311 : ℝ) / 100000) :=
    exp_lo_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  have he_hi : Real.exp ((39313 : ℝ) / 100000) < (123 : ℝ) / 83 :=
    exp_hi_of_deg7 (by norm_num) (by norm_num) (by norm_num)
  change (40 : ℝ) / 27 < (2 : ℝ) ^ w ∧ (2 : ℝ) ^ w < 123 / 83
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨he_lo.trans (Real.exp_lt_exp.mpr hm_lo),
    (Real.exp_lt_exp.mpr hm_hi).trans he_hi⟩

private lemma farey_den_ge_add (q : ℚ) (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c - a * d = 1)
    (hlo : (a : ℝ) / (b : ℝ) < (q : ℝ))
    (hhi : (q : ℝ) < (c : ℝ) / (d : ℝ)) : b + d ≤ (q.den : ℤ) := by
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Rat.cast_def] at hlo hhi
  have h₁ : a * (q.den : ℤ) < q.num * b := by
    exact_mod_cast (div_lt_div_iff₀ hb' hden).mp hlo
  have h₂ : q.num * d < c * (q.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hden hd').mp hhi
  have h₁' : 1 ≤ q.num * b - a * (q.den : ℤ) := by omega
  have h₂' : 1 ≤ c * (q.den : ℤ) - q.num * d := by omega
  have hsum : b + d ≤ b * (c * (q.den : ℤ) - q.num * d) +
      d * (q.num * b - a * (q.den : ℤ)) := by nlinarith
  have hid : b * (c * (q.den : ℤ) - q.num * d) +
      d * (q.num * b - a * (q.den : ℤ)) = (b * c - a * d) * (q.den : ℤ) := by ring
  rw [hid, hdet, one_mul] at hsum
  exact hsum

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w hw he q _ hq100
  obtain ⟨ha, hb⟩ := omega_bounds_100 w hw he
  obtain ⟨hx₁, hx₂⟩ := exp_gap_100 w ha hb
  obtain ⟨hy₁, hy₂⟩ := rpow_gap_100 w ha hb
  have hq' : (q.den : ℤ) ≤ 100 := by exact_mod_cast hq100
  constructor
  · intro h
    rw [h] at hx₁ hx₂
    have := farey_den_ge_add q 16 39 39 95 (by decide) (by decide) (by decide)
      (by simpa using hx₁) (by simpa using hx₂)
    omega
  · intro h
    rw [h] at hy₁ hy₂
    have := farey_den_ge_add q 40 27 123 83 (by decide) (by decide) (by decide)
      (by simpa using hy₁) (by simpa using hy₂)
    omega
