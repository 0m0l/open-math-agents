import OMAStatements.S_oeis_a204098

open OMA.S_oeis_a204098

namespace OMA.P_oeis_a204098

lemma heron_of (a b n p h : ℚ) (hnh : n * h = 2) (hA : a ^ 2 = p ^ 2 + h ^ 2)
    (hB : b ^ 2 = (n - p) ^ 2 + h ^ 2) :
    (a + b + n) * (-a + b + n) * (a - b + n) * (a + b - n) = 16 := by
  linear_combination (-(a ^ 2 + p ^ 2 + h ^ 2) + 2 * b ^ 2 + 2 * n ^ 2) * hA +
    (-(b ^ 2 + (n - p) ^ 2 + h ^ 2) + 2 * (p ^ 2 + h ^ 2) + 2 * n ^ 2) * hB +
    4 * (n * h + 2) * hnh

lemma tri_of (a b n : ℚ) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (h : (a + b + n) * (-a + b + n) * (a - b + n) * (a + b - n) = 16) :
    a + b > n ∧ n + a > b ∧ n + b > a := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have h1 : 0 < -a + b + n := by linarith
    have h2 : 0 < a - b + n := by linarith
    have h3 : 0 < (a + b + n) * (-a + b + n) * (a - b + n) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le (show a + b - n ≤ 0 by linarith)]
  · by_contra hc
    push_neg at hc
    have h1 : 0 < -a + b + n := by linarith
    have h2 : 0 < a + b - n := by linarith
    have h3 : 0 < (a + b + n) * (-a + b + n) * (a + b - n) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le (show a - b + n ≤ 0 by linarith)]
  · by_contra hc
    push_neg at hc
    have h1 : 0 < a - b + n := by linarith
    have h2 : 0 < a + b - n := by linarith
    have h3 : 0 < (a + b + n) * (a - b + n) * (a + b - n) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le (show -a + b + n ≤ 0 by linarith)]

lemma quartic_eq (n : ℕ) (x : ℚ) :
    quartic n x = ((n : ℚ) ^ 2 * (1 - x ^ 2) - 4 * x) ^ 2 + 4 * (1 - x ^ 2) ^ 2 := by
  unfold quartic
  ring

lemma iff_main (n : ℕ) (hn0 : 0 < n) :
    HasTriangle n ↔ ∃ x y : ℚ, -1 < x ∧ x < 1 ∧ y ^ 2 = quartic n x := by
  have hn : (0 : ℚ) < n := by exact_mod_cast hn0
  constructor
  · rintro ⟨a, b, ha, hb, _, _, _, hH⟩
    set N : ℚ := (n : ℚ) with hN
    set P : ℚ := (a ^ 2 - b ^ 2 + N ^ 2) / 2 with hP
    have hH2 : (N * a) ^ 2 - P ^ 2 = 4 := by
      rw [hP]
      linear_combination hH / 4
    have hna : 0 < N * a := mul_pos hn ha
    have hu : 0 < N * a + P := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ N * a - P by linarith) hc]
    set u : ℚ := N * a + P with hu_def
    have hu2 : u + 2 ≠ 0 := by linarith
    set x : ℚ := (u - 2) / (u + 2) with hx_def
    have hx : x * (u + 2) = u - 2 := by
      rw [hx_def]; field_simp
    have hkey0 : (P * (1 - x ^ 2) - 4 * x) * (u + 2) ^ 2 = 0 := by
      rw [hu_def] at hx ⊢
      linear_combination (-P * (x * (N * a + P + 2) + (N * a + P - 2)) -
        4 * (N * a + P + 2)) * hx - 4 * hH2
    have hkey : P * (1 - x ^ 2) = 4 * x := by
      have := mul_eq_zero.mp hkey0
      rcases this with h | h
      · linarith
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hu2
    have hbb : N ^ 2 * b ^ 2 = (N ^ 2 - P) ^ 2 + 4 := by
      rw [hP]
      linear_combination hH2
    refine ⟨x, N * b * (1 - x ^ 2), ?_, ?_, ?_⟩
    · rw [hx_def, lt_div_iff₀ (by linarith)]
      linarith
    · rw [hx_def, div_lt_iff₀ (by linarith)]
      linarith
    · rw [quartic_eq]
      linear_combination (1 - x ^ 2) ^ 2 * hbb -
        (2 * N ^ 2 * (1 - x ^ 2) - P * (1 - x ^ 2) - 4 * x) * hkey
  · rintro ⟨x, y, hx1, hx2, hy⟩
    set N : ℚ := (n : ℚ) with hN
    have hD : 0 < 1 - x ^ 2 := by nlinarith
    have hND : 0 < N * (1 - x ^ 2) := mul_pos hn hD
    have hq : 0 < quartic n x := by
      rw [quartic_eq]; positivity
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [← hy] at hq
      norm_num at hq
    have hNne : N ≠ 0 := hn.ne'
    have hDne : 1 - x ^ 2 ≠ 0 := hD.ne'
    set a : ℚ := 2 * (1 + x ^ 2) / (N * (1 - x ^ 2)) with ha_def
    set b : ℚ := |y| / (N * (1 - x ^ 2)) with hb_def
    have ha : 0 < a := by rw [ha_def]; positivity
    have hb : 0 < b := by rw [hb_def]; exact div_pos (abs_pos.mpr hy0) hND
    have hH : (a + b + N) * (-a + b + N) * (a - b + N) * (a + b - N) = 16 := by
      apply heron_of a b N (4 * x / (N * (1 - x ^ 2))) (2 / N)
      · field_simp
      · rw [ha_def]
        field_simp
        ring
      · rw [hb_def, div_pow, sq_abs, hy, quartic_eq]
        field_simp
        ring
    obtain ⟨t1, t2, t3⟩ := tri_of a b N ha hb hn hH
    exact ⟨a, b, ha, hb, t1, t2, t3, hH⟩

end OMA.P_oeis_a204098

theorem OMA.solution : type_of% @OMA.S_oeis_a204098.main := by
  refine ⟨OMA.P_oeis_a204098.iff_main, ?_⟩
  rw [OMA.P_oeis_a204098.iff_main 5 (by norm_num)]
  refine ⟨17 / 61, 81940 / 3721, by norm_num, by norm_num, ?_⟩
  unfold quartic
  norm_num
