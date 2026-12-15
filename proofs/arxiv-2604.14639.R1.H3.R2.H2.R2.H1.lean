import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2

-- Step arxiv-2604.14639.R1.H3.R2.H2.R2.H1: hypothesis H1 of reduction arxiv-2604.14639.R1.H3.R2.H2.R2
-- Credit: @Cameron-Lyons
-- H1 := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m ≤ 4 →
--   ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
--     r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
--     ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 →
--       s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
--       s ≠ r → x m l a s < x m l a r

open OMA.S_arxiv_2604_14639

private lemma pow_le_pow_real {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (l : ℕ) : c ^ l ≤ d ^ l :=
  pow_le_pow_left₀ hc hcd l

private lemma pow_lt_pow_real {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) {l : ℕ} (hl : 0 < l) :
    c ^ l < d ^ l :=
  pow_lt_pow_left₀ hcd hc hl.ne'

private lemma x_self_eq_one (m l : ℕ) {a : ℝ} (ha : 0 < a) : x m l a m = 1 := by
  unfold x
  have hpos : (0 : ℝ) < ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * a ^ i) ^ l := by
    refine Finset.sum_pos (fun i hi => ?_) Finset.nonempty_range_add_one
    have hch : 0 < m.choose i := Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have : (0 : ℝ) < (m.choose i : ℝ) := by exact_mod_cast hch
    positivity
  exact div_self hpos.ne'

private lemma x_zero_eq_one (m l : ℕ) (a : ℝ) : x m l a 0 = 1 := by
  simp [x]

private lemma x_two_1 (l : ℕ) (a : ℝ) :
    x 2 l a 1 = (1 + (2 : ℝ) ^ l * a ^ l) / (1 + a ^ l) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring_nf

private lemma x_three_1 (l : ℕ) (a : ℝ) :
    x 3 l a 1 = (1 + (3 : ℝ) ^ l * a ^ l) / (1 + a ^ l) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring_nf

private lemma x_three_2 (l : ℕ) (a : ℝ) :
    x 3 l a 2 =
      (1 + (3 : ℝ) ^ l * a ^ l + (3 : ℝ) ^ l * (a ^ l) ^ 2) /
        (1 + (2 : ℝ) ^ l * a ^ l + (a ^ l) ^ 2) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  have h1 : ((3 : ℝ) * a) ^ l = (3 : ℝ) ^ l * a ^ l := mul_pow 3 a l
  have h2 : ((3 : ℝ) * a ^ 2) ^ l = (3 : ℝ) ^ l * (a ^ l) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul]
  have h3 : ((2 : ℝ) * a) ^ l = (2 : ℝ) ^ l * a ^ l := mul_pow 2 a l
  have h4 : (a ^ 2) ^ l = (a ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
  rw [h1, h2, h3, h4]

private lemma x_four_1 (l : ℕ) (a : ℝ) :
    x 4 l a 1 = (1 + (4 : ℝ) ^ l * a ^ l) / (1 + a ^ l) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring_nf

private lemma x_four_2 (l : ℕ) (a : ℝ) :
    x 4 l a 2 =
      (1 + (4 : ℝ) ^ l * a ^ l + (6 : ℝ) ^ l * (a ^ l) ^ 2) /
        (1 + (2 : ℝ) ^ l * a ^ l + (a ^ l) ^ 2) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  have h1 : ((4 : ℝ) * a) ^ l = (4 : ℝ) ^ l * a ^ l := mul_pow 4 a l
  have h2 : ((6 : ℝ) * a ^ 2) ^ l = (6 : ℝ) ^ l * (a ^ l) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul]
  have h3 : ((2 : ℝ) * a) ^ l = (2 : ℝ) ^ l * a ^ l := mul_pow 2 a l
  have h4 : (a ^ 2) ^ l = (a ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
  rw [h1, h2, h3, h4]

private lemma x_four_3 (l : ℕ) (a : ℝ) :
    x 4 l a 3 =
      (1 + (4 : ℝ) ^ l * a ^ l + (6 : ℝ) ^ l * (a ^ l) ^ 2 + (4 : ℝ) ^ l * (a ^ l) ^ 3) /
        (1 + (3 : ℝ) ^ l * a ^ l + (3 : ℝ) ^ l * (a ^ l) ^ 2 + (a ^ l) ^ 3) := by
  simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  have h1 : ((4 : ℝ) * a) ^ l = (4 : ℝ) ^ l * a ^ l := mul_pow 4 a l
  have h2 : ((6 : ℝ) * a ^ 2) ^ l = (6 : ℝ) ^ l * (a ^ l) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul]
  have h3 : ((4 : ℝ) * a ^ 3) ^ l = (4 : ℝ) ^ l * (a ^ l) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm 3 l, pow_mul]
  have h4 : ((3 : ℝ) * a) ^ l = (3 : ℝ) ^ l * a ^ l := mul_pow 3 a l
  have h5 : ((3 : ℝ) * a ^ 2) ^ l = (3 : ℝ) ^ l * (a ^ l) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul]
  have h6 : (a ^ 3) ^ l = (a ^ l) ^ 3 := by rw [← pow_mul, mul_comm 3 l, pow_mul]
  rw [h1, h2, h3, h4, h5, h6]

private lemma x_four_3_lt_2 {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) :
    x 4 l a 3 < x 4 l a 2 := by
  rw [x_four_3, x_four_2]
  set A : ℝ := a ^ l
  have hA : 0 < A := pow_pos ha l
  have hd2 : 0 < 1 + (2 : ℝ) ^ l * A + A ^ 2 := by positivity
  have hd3 : 0 < 1 + (3 : ℝ) ^ l * A + (3 : ℝ) ^ l * A ^ 2 + A ^ 3 := by positivity
  rw [div_lt_div_iff₀ hd3 hd2]
  have h32 : (2 : ℝ) ^ l < (3 : ℝ) ^ l := pow_lt_pow_real (by norm_num) (by norm_num) hl
  have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ l := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl
  have h64 : (4 : ℝ) ^ l < (6 : ℝ) ^ l := pow_lt_pow_real (by norm_num) (by norm_num) hl
  have hc1 : (0 : ℝ) < (3 : ℝ) ^ l - (2 : ℝ) ^ l := by linarith
  have hc2 : (0 : ℝ) < ((3 : ℝ) ^ l - 1) + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l) := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) l]
  have hc3 : (0 : ℝ) < 1 + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - 2) +
      (6 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l) := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) l, pow_pos (by norm_num : (0 : ℝ) < 6) l]
  have hc4 : (0 : ℝ) < (4 : ℝ) ^ l + (6 : ℝ) ^ l * ((3 : ℝ) ^ l - 1) - (4 : ℝ) ^ l * (2 : ℝ) ^ l := by
    have h18 : (6 : ℝ) ^ l * (3 : ℝ) ^ l = (18 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have h8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have hsplit : (6 : ℝ) ^ l * ((3 : ℝ) ^ l - 1) - (4 : ℝ) ^ l * (2 : ℝ) ^ l =
        (18 : ℝ) ^ l - (6 : ℝ) ^ l - (8 : ℝ) ^ l := by
      linarith [h18, h8]
    have h18_ge : (6 : ℝ) ^ l + (8 : ℝ) ^ l < (18 : ℝ) ^ l := by
      have h1 : (6 : ℝ) ^ l ≤ (9 : ℝ) ^ l := pow_le_pow_real (by norm_num) (by norm_num) l
      have h2 : (8 : ℝ) ^ l < (9 : ℝ) ^ l := pow_lt_pow_real (by norm_num) (by norm_num) hl
      have h3 : (2 : ℝ) * (9 : ℝ) ^ l ≤ (18 : ℝ) ^ l := by
        have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ l := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl
        have hmul : (2 : ℝ) ^ l * (9 : ℝ) ^ l = (18 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9) l]
      linarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ l := by positivity
    linarith
  have hc5 : (0 : ℝ) < (6 : ℝ) ^ l - (4 : ℝ) ^ l := by linarith
  have hdiff :
      (1 + (4 : ℝ) ^ l * A + (6 : ℝ) ^ l * A ^ 2) *
          (1 + (3 : ℝ) ^ l * A + (3 : ℝ) ^ l * A ^ 2 + A ^ 3) -
        (1 + (4 : ℝ) ^ l * A + (6 : ℝ) ^ l * A ^ 2 + (4 : ℝ) ^ l * A ^ 3) *
          (1 + (2 : ℝ) ^ l * A + A ^ 2) =
      ((3 : ℝ) ^ l - (2 : ℝ) ^ l) * A +
        (((3 : ℝ) ^ l - 1) + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l)) * A ^ 2 +
        (1 + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - 2) + (6 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l)) * A ^ 3 +
        ((4 : ℝ) ^ l + (6 : ℝ) ^ l * ((3 : ℝ) ^ l - 1) - (4 : ℝ) ^ l * (2 : ℝ) ^ l) * A ^ 4 +
        ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 5 := by ring
  have hpos : (0 : ℝ) <
      ((3 : ℝ) ^ l - (2 : ℝ) ^ l) * A +
        (((3 : ℝ) ^ l - 1) + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l)) * A ^ 2 +
        (1 + (4 : ℝ) ^ l * ((3 : ℝ) ^ l - 2) + (6 : ℝ) ^ l * ((3 : ℝ) ^ l - (2 : ℝ) ^ l)) * A ^ 3 +
        ((4 : ℝ) ^ l + (6 : ℝ) ^ l * ((3 : ℝ) ^ l - 1) - (4 : ℝ) ^ l * (2 : ℝ) ^ l) * A ^ 4 +
        ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 5 := by positivity
  linarith

private lemma x_four_1_lt_2_of_two_le {l a : ℕ} (hl : 0 < l) (ha : 2 ≤ a) :
    x 4 l a 1 < x 4 l a 2 := by
  rw [x_four_1, x_four_2]
  set A : ℝ := (a : ℝ) ^ l
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hAp2 : (2 : ℝ) ^ l ≤ A := pow_le_pow_real (by norm_num) ha2 l
  have hA : 0 < A := by
    have : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    linarith
  have hd1 : 0 < 1 + A := by linarith
  have hd2 : 0 < 1 + (2 : ℝ) ^ l * A + A ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      (1 + (4 : ℝ) ^ l * A + (6 : ℝ) ^ l * A ^ 2) * (1 + A) -
        (1 + (4 : ℝ) ^ l * A) * (1 + (2 : ℝ) ^ l * A + A ^ 2) =
      A * (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 2 -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * A - ((2 : ℝ) ^ l - 1)) := by
    have h8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    linear_combination -h8 * A ^ 2
  have hc2 : (0 : ℝ) < (6 : ℝ) ^ l - (4 : ℝ) ^ l := by
    linarith [pow_lt_pow_real (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 6) hl]
  have hf_at_p2 :
      (0 : ℝ) < ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l) ^ 2 -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * (2 : ℝ) ^ l - ((2 : ℝ) ^ l - 1) := by
    have h24 : (6 : ℝ) ^ l * ((2 : ℝ) ^ l) ^ 2 = (24 : ℝ) ^ l := by
      rw [← pow_mul, mul_comm l 2, pow_mul, ← mul_pow]; norm_num
    have h16a : (4 : ℝ) ^ l * ((2 : ℝ) ^ l) ^ 2 = (16 : ℝ) ^ l := by
      rw [← pow_mul, mul_comm l 2, pow_mul, ← mul_pow]; norm_num
    have h16b : (8 : ℝ) ^ l * (2 : ℝ) ^ l = (16 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have h12 : (6 : ℝ) ^ l * (2 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have h8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have hsim :
        ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l) ^ 2 -
          ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * (2 : ℝ) ^ l - ((2 : ℝ) ^ l - 1) =
        (24 : ℝ) ^ l - 2 * (16 : ℝ) ^ l + (12 : ℝ) ^ l + (8 : ℝ) ^ l - 2 * (2 : ℝ) ^ l + 1 := by
      linear_combination h24 - h16a - h16b + h12 + h8
    rw [hsim]
    rcases eq_or_lt_of_le (show 1 ≤ l by omega) with rfl | hl2
    · norm_num
    · have h24_gt : 2 * (16 : ℝ) ^ l ≤ (24 : ℝ) ^ l := by
        have h32 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ l := by
          have : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ l :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this
          linarith
        have hmul : (3 / 2 : ℝ) ^ l * (16 : ℝ) ^ l = (24 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) l]
      have h12_gt : 2 * (2 : ℝ) ^ l ≤ (12 : ℝ) ^ l := by
        have h6 : (2 : ℝ) ≤ (6 : ℝ) ^ l := by
          have : (6 : ℝ) ^ 1 ≤ (6 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
          norm_num at this
          linarith
        have hmul : (6 : ℝ) ^ l * (2 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) l]
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ l := by positivity
      linarith
  have hslope :
      (0 : ℝ) ≤ ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (A + (2 : ℝ) ^ l) -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) := by
    have hstep1 :
        2 * ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (2 : ℝ) ^ l ≤
          ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (A + (2 : ℝ) ^ l) := by
      nlinarith
    have h12 : (6 : ℝ) ^ l * (2 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have h8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have hstep2 :
        (0 : ℝ) ≤ 2 * (12 : ℝ) ^ l - 3 * (8 : ℝ) ^ l + (6 : ℝ) ^ l + (4 : ℝ) ^ l - 1 := by
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with rfl | hl2
      · norm_num
      · have h12_gt : 3 * (8 : ℝ) ^ l ≤ 2 * (12 : ℝ) ^ l := by
          have h32 : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ l := by
            simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hl
          have hmul : (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) l]
        have h6ge : (1 : ℝ) ≤ (6 : ℝ) ^ l := one_le_pow₀ (by norm_num)
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ l := by positivity
        linarith
    linarith [hstep1, hstep2, h12, h8]
  have hmono :
      ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l) ^ 2 -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * (2 : ℝ) ^ l - ((2 : ℝ) ^ l - 1) ≤
      ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 2 -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * A - ((2 : ℝ) ^ l - 1) := by
    have hfac :
        (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 2 -
            ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * A - ((2 : ℝ) ^ l - 1)) -
          (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l) ^ 2 -
            ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * (2 : ℝ) ^ l - ((2 : ℝ) ^ l - 1)) =
        (A - (2 : ℝ) ^ l) * (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (A + (2 : ℝ) ^ l) -
          ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1)) := by ring
    have hprod : (0 : ℝ) ≤ (A - (2 : ℝ) ^ l) * (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (A + (2 : ℝ) ^ l) -
        ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1)) :=
      mul_nonneg (by linarith) hslope
    linarith
  have hpos : (0 : ℝ) < A * (((6 : ℝ) ^ l - (4 : ℝ) ^ l) * A ^ 2 -
      ((8 : ℝ) ^ l - (6 : ℝ) ^ l - (4 : ℝ) ^ l + 1) * A - ((2 : ℝ) ^ l - 1)) :=
    mul_pos hA (lt_of_lt_of_le hf_at_p2 hmono)
  linarith

private lemma x_four_a1_cmp {l : ℕ} (hl : 0 < l) :
    (l ≤ 2 → x 4 l 1 1 < x 4 l 1 2) ∧ (3 ≤ l → x 4 l 1 2 < x 4 l 1 1) := by
  have hd1 : (0 : ℝ) < 1 + (1 : ℝ) ^ l := by positivity
  have hd2 : (0 : ℝ) < 1 + (2 : ℝ) ^ l * (1 : ℝ) ^ l + ((1 : ℝ) ^ l) ^ 2 := by positivity
  constructor
  · intro hle
    rw [x_four_1, x_four_2, div_lt_div_iff₀ hd1 hd2]
    interval_cases l <;> norm_num
  · intro hge
    rw [x_four_2, x_four_1, div_lt_div_iff₀ hd2 hd1]
    simp only [one_pow, mul_one]
    have h8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
    have hgt : 2 * (6 : ℝ) ^ l < (8 : ℝ) ^ l := by
      have h43 : (2 : ℝ) < (4 / 3 : ℝ) ^ l := by
        have : (4 / 3 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hge
        norm_num at this
        linarith
      have hmul : (4 / 3 : ℝ) ^ l * (6 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) l]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    linear_combination hgt + h2pos - h8

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2.H1 := by
  intro l a m hl ha hm2 hm4
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hA : (0 : ℝ) < (a : ℝ) ^ l := pow_pos haR l
  interval_cases m
  · -- m = 2: (3a + 2) / (2a + 1) = 1
    have hc : (a * 2 + a + 2) / (2 * a + 1) = 1 := by
      have h1 : 1 * (2 * a + 1) ≤ a * 2 + a + 2 := by omega
      have h2 : a * 2 + a + 2 < 2 * (2 * a + 1) := by omega
      have hge : 1 ≤ (a * 2 + a + 2) / (2 * a + 1) := (Nat.le_div_iff_mul_le (by omega)).2 h1
      have hlt : (a * 2 + a + 2) / (2 * a + 1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
      omega
    refine ⟨1, by omega, by omega, ?_⟩
    intro s hs1 hs2 hne
    have hs_le : s ≤ 2 := by omega
    have h1_gt : (1 : ℝ) < x 2 l (a : ℝ) 1 := by
      rw [x_two_1, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + (a : ℝ) ^ l)]
      have h2l : (1 : ℝ) < (2 : ℝ) ^ l := by
        simpa only [one_pow] using pow_lt_pow_real (by norm_num) (by norm_num : (1 : ℝ) < 2) hl
      nlinarith
    interval_cases s
    · rw [x_zero_eq_one]; exact h1_gt
    · exact (hne rfl).elim
    · rw [x_self_eq_one 2 l haR]; exact h1_gt
  · -- m = 3: (4a + 2) / (2a + 1) = 2
    have hc : (a * 3 + a + 2) / (2 * a + 1) = 2 := by
      have h : a * 3 + a + 2 = (2 * a + 1) * 2 := by ring
      rw [h, Nat.mul_div_cancel_left 2 (by omega)]
    refine ⟨1, by omega, by omega, ?_⟩
    intro s hs1 hs2 hne
    have hs_lo : 1 ≤ s := by omega
    have hs_hi : s ≤ 3 := by omega
    have h1_gt : (1 : ℝ) < x 3 l (a : ℝ) 1 := by
      rw [x_three_1, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + (a : ℝ) ^ l)]
      have h3l : (1 : ℝ) < (3 : ℝ) ^ l := by
        simpa only [one_pow] using pow_lt_pow_real (by norm_num) (by norm_num : (1 : ℝ) < 3) hl
      nlinarith
    have h2_lt_1 : x 3 l (a : ℝ) 2 < x 3 l (a : ℝ) 1 := by
      rw [x_three_2, x_three_1]
      set A : ℝ := (a : ℝ) ^ l
      have hd1 : (0 : ℝ) < 1 + A := by positivity
      have hd2 : (0 : ℝ) < 1 + (2 : ℝ) ^ l * A + A ^ 2 := by positivity
      rw [div_lt_div_iff₀ hd2 hd1]
      have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ l := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl
      have h3l : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
      have h6 : (3 : ℝ) ^ l * (2 : ℝ) ^ l = (6 : ℝ) ^ l := by rw [← mul_pow]; norm_num
      have hdiff :
          (1 + (3 : ℝ) ^ l * A) * (1 + (2 : ℝ) ^ l * A + A ^ 2) -
            (1 + (3 : ℝ) ^ l * A + (3 : ℝ) ^ l * A ^ 2) * (1 + A) =
          ((2 : ℝ) ^ l - 1) * A + ((3 : ℝ) ^ l * ((2 : ℝ) ^ l - 2) + 1) * A ^ 2 := by ring
      have hc1 : (0 : ℝ) < (2 : ℝ) ^ l - 1 := by linarith
      have hc2 : (0 : ℝ) < (3 : ℝ) ^ l * ((2 : ℝ) ^ l - 2) + 1 := by nlinarith
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ l - 1) * A + ((3 : ℝ) ^ l * ((2 : ℝ) ^ l - 2) + 1) * A ^ 2 := by
        positivity
      linarith
    interval_cases s
    · exact (hne rfl).elim
    · exact h2_lt_1
    · rw [x_self_eq_one 3 l haR]; exact h1_gt
  · -- m = 4: (5a + 2) / (2a + 1) = 2
    have hc : (a * 4 + a + 2) / (2 * a + 1) = 2 := by
      have h1 : 2 * (2 * a + 1) ≤ a * 4 + a + 2 := by omega
      have h2 : a * 4 + a + 2 < 3 * (2 * a + 1) := by omega
      have hge : 2 ≤ (a * 4 + a + 2) / (2 * a + 1) := (Nat.le_div_iff_mul_le (by omega)).2 h1
      have hlt : (a * 4 + a + 2) / (2 * a + 1) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
      omega
    have h32 : x 4 l (a : ℝ) 3 < x 4 l (a : ℝ) 2 := x_four_3_lt_2 hl haR
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hl2 : l ≤ 2
      · refine ⟨2, by omega, by omega, ?_⟩
        intro s hs1 hs2 hne
        have h12 : x 4 l 1 1 < x 4 l 1 2 := (x_four_a1_cmp hl).1 hl2
        have hs_lo : 1 ≤ s := by omega
        have hs_hi : s ≤ 3 := by omega
        interval_cases s
        · simpa using h12
        · exact (hne rfl).elim
        · simpa using h32
      · refine ⟨1, by omega, by omega, ?_⟩
        intro s hs1 hs2 hne
        have h21 : x 4 l 1 2 < x 4 l 1 1 := (x_four_a1_cmp hl).2 (by omega)
        have hs_lo : 1 ≤ s := by omega
        have hs_hi : s ≤ 3 := by omega
        interval_cases s
        · exact (hne rfl).elim
        · simpa using h21
        · simpa using (by simpa using h32 : x 4 l 1 3 < x 4 l 1 2).trans h21
    · refine ⟨2, by omega, by omega, ?_⟩
      intro s hs1 hs2 hne
      have h12 : x 4 l (a : ℝ) 1 < x 4 l (a : ℝ) 2 := x_four_1_lt_2_of_two_le hl (by omega)
      have hs_lo : 1 ≤ s := by omega
      have hs_hi : s ≤ 3 := by omega
      interval_cases s
      · exact h12
      · exact (hne rfl).elim
      · exact h32
