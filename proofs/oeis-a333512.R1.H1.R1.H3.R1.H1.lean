import OMAReductions.R_oeis_a333512_R1_H1_R1_H3_R1

-- Step oeis-a333512.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a333512.R1.H1.R1.H3.R1
-- Credit: @seionwon; carry-chain method adapted from @yuka30240 (d = 7 proof)
-- Proof via adjacent-base 0th/1st/2nd/3rd-order palindromic carry-chain congruences on the
-- middle bases t = b + 1 and t + 1 = b + 2 (plus outer-base congruences on b and b + 3),
-- reducing all cases to 11 <= t <= 269, followed by kernel verification.

namespace OMA.P_oeis_a333512_R1_H1_R1_H3_R1_H1

private lemma nine_digit_bounds {B a c e g m : ℤ} (hB : 2 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hg0 : 0 ≤ g) (hg : g < B)
    (hm0 : 0 ≤ m) (hm : m < B) :
    a * B ^ 8 + c * B ^ 7 <
        a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
          g * (B ^ 5 + B ^ 3) + m * B ^ 4 ∧
      a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
          g * (B ^ 5 + B ^ 3) + m * B ^ 4 <
        a * B ^ 8 + (c + 1) * B ^ 7 := by
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have hB4 : 0 < B ^ 4 := by positivity
  have hB5 : 0 < B ^ 5 := by positivity
  have hB6 : 0 < B ^ 6 := by positivity
  constructor
  · have h1 : 0 ≤ c * B := mul_nonneg hc0 (by omega)
    have h2 : 0 ≤ e * (B ^ 6 + B ^ 2) := mul_nonneg he0 (by positivity)
    have h3 : 0 ≤ g * (B ^ 5 + B ^ 3) := mul_nonneg hg0 (by positivity)
    have h4 : 0 ≤ m * B ^ 4 := mul_nonneg hm0 (by positivity)
    linarith
  · have h1 : 0 ≤ (B - 1 - e) * B ^ 6 := mul_nonneg (by omega) hB6.le
    have h2 : 0 ≤ (B - 1 - g) * B ^ 5 := mul_nonneg (by omega) hB5.le
    have h3 : 0 ≤ (B - 1 - m) * B ^ 4 := mul_nonneg (by omega) hB4.le
    have h4 : 0 ≤ (B - 1 - g) * B ^ 3 := mul_nonneg (by omega) hB3.le
    have h5 : 0 ≤ (B - 1 - e) * B ^ 2 := mul_nonneg (by omega) hB2.le
    have h6 : 0 ≤ (B - 1 - c) * B := mul_nonneg (by omega) (by omega)
    have h7 : 0 < B - a := by omega
    have hexp : (a * B ^ 8 + (c + 1) * B ^ 7) -
        (a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
          g * (B ^ 5 + B ^ 3) + m * B ^ 4) =
        (B - 1 - e) * B ^ 6 + (B - 1 - g) * B ^ 5 + (B - 1 - m) * B ^ 4 +
        (B - 1 - g) * B ^ 3 + (B - 1 - e) * B ^ 2 + (B - 1 - c) * B + (B - a) := by
      ring
    linarith

private lemma nine_digit_leading_bounds {B a c e g m : ℤ} (hB : 2 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hg0 : 0 ≤ g) (hg : g < B)
    (hm0 : 0 ≤ m) (hm : m < B) :
    a * B ^ 8 < a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
        g * (B ^ 5 + B ^ 3) + m * B ^ 4 ∧
      a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
        g * (B ^ 5 + B ^ 3) + m * B ^ 4 < (a + 1) * B ^ 8 := by
  obtain ⟨hlo, hhi⟩ := nine_digit_bounds hB ha0 ha hc0 hc he0 he hg0 hg hm0 hm
  have hB7 : 0 < B ^ 7 := by positivity
  constructor
  · have : 0 ≤ c * B ^ 7 := mul_nonneg hc0 hB7.le
    linarith
  · have : (c + 1) * B ^ 7 ≤ B * B ^ 7 := mul_le_mul_of_nonneg_right (by omega) hB7.le
    have hB8 : B * B ^ 7 = B ^ 8 := by ring
    linarith

private lemma adjacent_upper {B a c e g m A C E G M : ℤ} (hB : 5 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (he0 : 0 ≤ e) (he : e < B) (hg0 : 0 ≤ g) (hg : g < B)
    (hm0 : 0 ≤ m) (hm : m < B)
    (hA0 : 0 < A) (hA : A < B + 1) (hC0 : 0 ≤ C) (hC : C < B + 1)
    (heq : a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
        g * (B ^ 5 + B ^ 3) + m * B ^ 4 =
      A * ((B + 1) ^ 8 + 1) + C * ((B + 1) ^ 7 + (B + 1)) +
        E * ((B + 1) ^ 6 + (B + 1) ^ 2) + G * ((B + 1) ^ 5 + (B + 1) ^ 3) +
        M * (B + 1) ^ 4) :
    ∃ k r u w : ℤ, -4 ≤ k ∧ k ≤ 4 ∧ 0 ≤ r ∧ r ≤ 4 ∧
      2 * a - 2 * c + 2 * e - 2 * g + m - A = k * (B + 1) ∧
      4 * A + C = r * (B + 1) + k ∧
      16 * a - 9 * c + 4 * e - g + 6 * A - E - (r + 4 * k) = u * (B + 1) ∧
      14 * A - 3 * E - G - 3 * r - 6 * k + u = w * (B + 1) := by
  set x : ℤ := B + 1
  set k : ℤ := -((a - A) * x ^ 7 + (-8 * a + c - C) * x ^ 6 + (28 * a - 7 * c + e - E) * x ^ 5 +
    (-56 * a + 21 * c - 6 * e + g - G) * x ^ 4 + (70 * a - 35 * c + 15 * e - 5 * g + m - M) * x ^ 3 +
    (-56 * a + 35 * c - 20 * e + 11 * g - 4 * m - G) * x ^ 2 +
    (28 * a - 21 * c + 16 * e - 13 * g + 6 * m - E) * x +
    (-8 * a + 8 * c - 8 * e + 8 * g - 4 * m - C))
  have hk_eq : 2 * a - 2 * c + 2 * e - 2 * g + m - A = k * x := by
    dsimp [k, x]
    linear_combination heq
  have hk_lo : -4 ≤ k := by
    by_contra! hlt
    have h1 : k * x ≤ -5 * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  have hk_hi : k ≤ 4 := by
    by_contra! hgt
    have h1 : 5 * x ≤ k * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  set q1 : ℤ := -((a - A) * x ^ 6 + (-8 * a + c - C) * x ^ 5 + (28 * a - 7 * c + e - E) * x ^ 4 +
    (-56 * a + 21 * c - 6 * e + g - G) * x ^ 3 + (70 * a - 35 * c + 15 * e - 5 * g + m - M) * x ^ 2 +
    (-56 * a + 35 * c - 20 * e + 11 * g - 4 * m - G) * x +
    (28 * a - 21 * c + 16 * e - 13 * g + 6 * m - E))
  have hkq1 : q1 * x - k = -8 * a + 8 * c - 8 * e + 8 * g - 4 * m - C := by
    dsimp [q1, k]
    ring
  set r : ℤ := -q1 - 4 * k
  have hr_eq : 4 * A + C = r * x + k := by
    dsimp [r]
    linear_combination -4 * hk_eq - hkq1
  have hr_lo : 0 ≤ r := by
    by_contra! hlt
    have h1 : r * x ≤ -1 * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  have hr_hi : r ≤ 4 := by
    by_contra! hgt
    have h1 : 5 * x ≤ r * x := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x)
    omega
  set q2 : ℤ := -((a - A) * x ^ 5 + (-8 * a + c - C) * x ^ 4 + (28 * a - 7 * c + e - E) * x ^ 3 +
    (-56 * a + 21 * c - 6 * e + g - G) * x ^ 2 + (70 * a - 35 * c + 15 * e - 5 * g + m - M) * x +
    (-56 * a + 35 * c - 20 * e + 11 * g - 4 * m - G))
  have hq12 : q2 * x - q1 = 28 * a - 21 * c + 16 * e - 13 * g + 6 * m - E := by
    dsimp [q2, q1]
    ring
  set u : ℤ := q2 - 6 * k
  have hu_eq : 16 * a - 9 * c + 4 * e - g + 6 * A - E - (r + 4 * k) = u * x := by
    dsimp [u, r]
    linear_combination hq12 - 6 * hk_eq
  set q3 : ℤ := -((a - A) * x ^ 4 + (-8 * a + c - C) * x ^ 3 + (28 * a - 7 * c + e - E) * x ^ 2 +
    (-56 * a + 21 * c - 6 * e + g - G) * x + (70 * a - 35 * c + 15 * e - 5 * g + m - M))
  have hq23 : q3 * x - q2 = -56 * a + 35 * c - 20 * e + 11 * g - 4 * m - G := by
    dsimp [q3, q2]
    ring
  set w : ℤ := q3 + 3 * q2 - 14 * k
  have hw_eq : 14 * A - 3 * E - G - 3 * r - 6 * k + u = w * x := by
    dsimp [w, u, r]
    linear_combination -hq23 - 3 * hq12 - 14 * hk_eq
  exact ⟨k, r, u, w, hk_lo, hk_hi, hr_lo, hr_hi, hk_eq, hr_eq, hu_eq, hw_eq⟩

private lemma adjacent_lower {B a c e g m A C E G M : ℤ} (hB : 5 ≤ B)
    (ha0 : 0 < a) (ha : a < B) (hc0 : 0 ≤ c) (hc : c < B)
    (hA0 : 0 < A) (hA : A < B + 1) (hC0 : 0 ≤ C) (hC : C < B + 1)
    (hE0 : 0 ≤ E) (hE : E < B + 1) (hG0 : 0 ≤ G) (hG : G < B + 1)
    (hM0 : 0 ≤ M) (hM : M < B + 1)
    (heq : a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
        g * (B ^ 5 + B ^ 3) + m * B ^ 4 =
      A * ((B + 1) ^ 8 + 1) + C * ((B + 1) ^ 7 + (B + 1)) +
        E * ((B + 1) ^ 6 + (B + 1) ^ 2) + G * ((B + 1) ^ 5 + (B + 1) ^ 3) +
        M * (B + 1) ^ 4) :
    ∃ l s v z : ℤ, 0 ≤ l ∧ l ≤ 8 ∧ 0 ≤ s ∧ s ≤ 4 ∧
      2 * A + 2 * C + 2 * E + 2 * G + M - a = l * B ∧
      4 * a - c = s * B - l ∧
      16 * A + 9 * C + 4 * E + G + 6 * a - e + (s + 4 * l) = v * B ∧
      14 * a - 3 * e + g + 3 * s + 6 * l - v = z * B := by
  set l : ℤ := -((A - a) * B ^ 7 + (8 * A + C - c) * B ^ 6 + (28 * A + 7 * C + E - e) * B ^ 5 +
    (56 * A + 21 * C + 6 * E + G - g) * B ^ 4 + (70 * A + 35 * C + 15 * E + 5 * G + M - m) * B ^ 3 +
    (56 * A + 35 * C + 20 * E + 11 * G + 4 * M - g) * B ^ 2 +
    (28 * A + 21 * C + 16 * E + 13 * G + 6 * M - e) * B +
    (8 * A + 8 * C + 8 * E + 8 * G + 4 * M - c))
  have hl_eq : 2 * A + 2 * C + 2 * E + 2 * G + M - a = l * B := by
    dsimp [l]
    linear_combination -heq
  have hl_lo : 0 ≤ l := by
    by_contra! hlt
    have h1 : l * B ≤ -1 * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  have hl_hi : l ≤ 8 := by
    by_contra! hgt
    have h1 : 9 * B ≤ l * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  set p1 : ℤ := -((A - a) * B ^ 6 + (8 * A + C - c) * B ^ 5 + (28 * A + 7 * C + E - e) * B ^ 4 +
    (56 * A + 21 * C + 6 * E + G - g) * B ^ 3 + (70 * A + 35 * C + 15 * E + 5 * G + M - m) * B ^ 2 +
    (56 * A + 35 * C + 20 * E + 11 * G + 4 * M - g) * B +
    (28 * A + 21 * C + 16 * E + 13 * G + 6 * M - e))
  have hlp1 : p1 * B - l = 8 * A + 8 * C + 8 * E + 8 * G + 4 * M - c := by
    dsimp [p1, l]
    ring
  set s : ℤ := p1 - 4 * l
  have hs_eq : 4 * a - c = s * B - l := by
    dsimp [s]
    linear_combination -4 * hl_eq + hlp1
  have hs_lo : 0 ≤ s := by
    by_contra! hlt
    have h1 : s * B ≤ -1 * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  have hs_hi : s ≤ 4 := by
    by_contra! hgt
    have h1 : 5 * B ≤ s * B := mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ B)
    omega
  set p2 : ℤ := -((A - a) * B ^ 5 + (8 * A + C - c) * B ^ 4 + (28 * A + 7 * C + E - e) * B ^ 3 +
    (56 * A + 21 * C + 6 * E + G - g) * B ^ 2 + (70 * A + 35 * C + 15 * E + 5 * G + M - m) * B +
    (56 * A + 35 * C + 20 * E + 11 * G + 4 * M - g))
  have hp12 : p2 * B - p1 = 28 * A + 21 * C + 16 * E + 13 * G + 6 * M - e := by
    dsimp [p2, p1]
    ring
  set v : ℤ := p2 - 6 * l
  have hv_eq : 16 * A + 9 * C + 4 * E + G + 6 * a - e + (s + 4 * l) = v * B := by
    dsimp [v, s]
    linear_combination hp12 - 6 * hl_eq
  set p3 : ℤ := -((A - a) * B ^ 4 + (8 * A + C - c) * B ^ 3 + (28 * A + 7 * C + E - e) * B ^ 2 +
    (56 * A + 21 * C + 6 * E + G - g) * B + (70 * A + 35 * C + 15 * E + 5 * G + M - m))
  have hp23 : p3 * B - p2 = 56 * A + 35 * C + 20 * E + 11 * G + 4 * M - g := by
    dsimp [p3, p2]
    ring
  set z : ℤ := 3 * p2 - p3 - 14 * l
  have hz_eq : 14 * a - 3 * e + g + 3 * s + 6 * l - v = z * B := by
    dsimp [z, v, s]
    linear_combination hp23 - 3 * hp12 - 14 * hl_eq
  exact ⟨l, s, v, z, hl_lo, hl_hi, hs_lo, hs_hi, hl_eq, hs_eq, hv_eq, hz_eq⟩

private lemma leading_le_sub_seven {t a : ℤ} (ht : 11 ≤ t) (h : a * t ^ 8 < (t - 1) ^ 9) :
    a ≤ t - 7 := by
  by_contra! hgt
  have h1 : (t - 6) * t ^ 8 ≤ a * t ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h2 : (t - 1) ^ 9 < (t - 6) * t ^ 8 := by
    set u : ℤ := t - 11
    have hu : 0 ≤ u := by omega
    have hexp : (t - 6) * t ^ 8 - (t - 1) ^ 9 =
        3 * u ^ 8 + 228 * u ^ 7 + 7476 * u ^ 6 + 137550 * u ^ 5 + 1543206 * u ^ 4 +
        10697988 * u ^ 3 + 43915908 * u ^ 2 + 93845721 * u + 71794405 := by
      dsimp [u]; ring
    have hpos : 0 < 3 * u ^ 8 + 228 * u ^ 7 + 7476 * u ^ 6 + 137550 * u ^ 5 + 1543206 * u ^ 4 +
        10697988 * u ^ 3 + 43915908 * u ^ 2 + 93845721 * u + 71794405 := by positivity
    linarith
  linarith

private lemma leading_le_sub_eight {t a : ℤ} (ht : 16 ≤ t) (h : a * t ^ 8 < (t - 1) ^ 9) :
    a ≤ t - 8 := by
  by_contra! hgt
  have h1 : (t - 7) * t ^ 8 ≤ a * t ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h2 : (t - 1) ^ 9 < (t - 7) * t ^ 8 := by
    set u : ℤ := t - 16
    have hu : 0 ≤ u := by omega
    have hexp : (t - 7) * t ^ 8 - (t - 1) ^ 9 =
        2 * u ^ 8 + 220 * u ^ 7 + 10388 * u ^ 6 + 273154 * u ^ 5 + 4326686 * u ^ 4 +
        41431852 * u ^ 3 + 224404580 * u ^ 2 + 556304503 * u + 211346289 := by
      dsimp [u]; ring
    have hpos : 0 < 2 * u ^ 8 + 220 * u ^ 7 + 10388 * u ^ 6 + 273154 * u ^ 5 + 4326686 * u ^ 4 +
        41431852 * u ^ 3 + 224404580 * u ^ 2 + 556304503 * u + 211346289 := by positivity
    linarith
  linarith

private lemma middle_base_params {B a c k r l s : ℤ} (hB : 11 ≤ B)
    (ha0 : 0 < a) (ha : a ≤ B - 7) (hc0 : 0 ≤ c) (hc : c < B)
    (hklo : -4 ≤ k) (hkhi : k ≤ 4) (_hrlo : 0 ≤ r) (_hrhi : r ≤ 4)
    (hllo : 0 ≤ l) (hlhi : l ≤ 8) (_hslo : 0 ≤ s) (_hshi : s ≤ 4)
    (h1 : 4 * a + c = r * B + k) (h2 : 4 * a - c = s * B - l) :
    8 * a = (r + s) * B + (k - l) ∧ 2 * c = (r - s) * B + (k + l) ∧
      1 ≤ r + s ∧ r + s ≤ 7 ∧ -1 ≤ r - s ∧ r - s ≤ 2 := by
  have ha8 : 8 * a = (r + s) * B + (k - l) := by linarith
  have hc2 : 2 * c = (r - s) * B + (k + l) := by linarith
  have hjlo : 1 ≤ r + s := by
    by_contra! hlt
    have : (r + s) * B ≤ 0 * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hjhi : r + s ≤ 7 := by
    by_contra! hgt
    have : 8 * B ≤ (r + s) * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hdlo : -1 ≤ r - s := by
    by_contra! hlt
    have : (r - s) * B ≤ -2 * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hdhi : r - s ≤ 2 := by
    by_contra! hgt
    have : 3 * B ≤ (r - s) * B := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  exact ⟨ha8, hc2, hjlo, hjhi, hdlo, hdhi⟩

private lemma leading_diff_bounds {t a1 c1 a2 c2 : ℤ} (ht : 60 ≤ t)
    (hc10 : 0 ≤ c1) (hc1 : c1 < t) (ha20 : 0 < a2) (ha2 : a2 ≤ t - 8)
    (hc20 : 0 ≤ c2) (hc2 : c2 < t + 1)
    (h1 : a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (h2 : a1 * t ^ 8 + c1 * t ^ 7 < a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7) :
    a2 ≤ a1 ∧ a1 - a2 ≤ 8 ∧ 8 * a2 + c2 - c1 ≤ (a1 - a2) * t ∧
      (a1 - a2) * t < 8 * a2 + c2 - c1 + 38 := by
  have ht7 : 0 < t ^ 7 := by positivity
  have hlin1 : (a2 * t + 8 * a2 + c2) * t ^ 7 < (a1 * t + c1 + 1) * t ^ 7 := by
    have hexp : a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 - (a2 * t + 8 * a2 + c2) * t ^ 7 =
        (28 * a2 + 7 * c2) * t ^ 6 + (56 * a2 + 21 * c2) * t ^ 5 +
        (70 * a2 + 35 * c2) * t ^ 4 + (56 * a2 + 35 * c2) * t ^ 3 +
        (28 * a2 + 21 * c2) * t ^ 2 + (8 * a2 + 7 * c2) * t + (a2 + c2) := by ring
    have hpos : 0 < (28 * a2 + 7 * c2) * t ^ 6 + (56 * a2 + 21 * c2) * t ^ 5 +
        (70 * a2 + 35 * c2) * t ^ 4 + (56 * a2 + 35 * c2) * t ^ 3 +
        (28 * a2 + 21 * c2) * t ^ 2 + (8 * a2 + 7 * c2) * t + (a2 + c2) := by positivity
    linarith
  have hcancel1 : a2 * t + 8 * a2 + c2 < a1 * t + c1 + 1 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_right hge ht7.le
    linarith
  have hlin2 : (a1 * t + c1) * t ^ 7 < (a2 * t + 8 * a2 + c2 + 38) * t ^ 7 := by
    have hexp : a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7 - (a2 * t + 8 * a2 + c2 + 1) * t ^ 7 =
        a2 * (28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1) +
        (c2 + 1) * (7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1) := by
      ring
    have hp1 : 0 ≤ 28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1 := by
      positivity
    have hp2 : 0 ≤ 7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1 := by
      positivity
    have hm1 : a2 * (28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1) ≤
        t * (28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hp1
    have hm2 : (c2 + 1) * (7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1) ≤
        (t + 1) * (7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hp2
    have hrem : t * (28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1) +
        (t + 1) * (7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1) <
        37 * t ^ 7 := by
      set u : ℤ := t - 60
      have hu : 0 ≤ u := by omega
      have hdiff : 37 * t ^ 7 -
          (t * (28 * t ^ 6 + 56 * t ^ 5 + 70 * t ^ 4 + 56 * t ^ 3 + 28 * t ^ 2 + 8 * t + 1) +
          (t + 1) * (7 * t ^ 6 + 21 * t ^ 5 + 35 * t ^ 4 + 35 * t ^ 3 + 21 * t ^ 2 + 7 * t + 1)) =
          2 * u ^ 7 + 756 * u ^ 6 + 120834 * u ^ 5 + 10546074 * u ^ 4 + 539753676 * u ^ 3 +
          16054703244 * u ^ 2 + 252999024471 * u + 1579987165859 := by
        dsimp [u]; ring
      have hpos : 0 < 2 * u ^ 7 + 756 * u ^ 6 + 120834 * u ^ 5 + 10546074 * u ^ 4 +
          539753676 * u ^ 3 + 16054703244 * u ^ 2 + 252999024471 * u + 1579987165859 := by
        positivity
      linarith
    linarith
  have hcancel2 : a1 * t + c1 < a2 * t + 8 * a2 + c2 + 38 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_right hge ht7.le
    linarith
  have ha2_le : a2 ≤ a1 := by
    by_contra! hlt
    have hbase : t ^ 8 < (t + 1) ^ 8 := pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have hm1 : a2 * t ^ 8 < a2 * (t + 1) ^ 8 := mul_lt_mul_of_pos_left hbase ha20
    have hm2 : (a1 + 1) * t ^ 8 ≤ a2 * t ^ 8 :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hlow : a1 * t ^ 8 + (c1 + 1) * t ^ 7 ≤ (a1 + 1) * t ^ 8 := by
      have : (c1 + 1) * t ^ 7 ≤ t * t ^ 7 := mul_le_mul_of_nonneg_right (by omega) ht7.le
      have : t * t ^ 7 = t ^ 8 := by ring
      linarith
    have h3 : 0 ≤ c2 * (t + 1) ^ 7 := mul_nonneg hc20 (by positivity)
    linarith
  have hdiff8 : a1 - a2 ≤ 8 := by
    by_contra! hgt
    have : 9 * t ≤ (a1 - a2) * t := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : (a1 - a2) * t = a1 * t - a2 * t := by ring
    linarith only [this, ‹9 * t ≤ (a1 - a2) * t›, hcancel2, ha2, hc10, hc2]
  exact ⟨ha2_le, hdiff8, by linarith, by linarith⟩

private lemma outer_a0_eq {t a0 a1 c1 p q : ℤ} (ht : 40 ≤ t)
    (hplo : -2 ≤ p) (hphi : p ≤ 2) (hqlo : 3 ≤ q) (hqhi : q ≤ 7)
    (ha1 : 8 * a1 = t + p) (hc1 : 2 * c1 = t + q)
    (h1 : a1 * t ^ 8 + c1 * t ^ 7 < (a0 + 1) * (t - 1) ^ 8)
    (h2 : a0 * (t - 1) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7) :
    a0 = a1 + 1 := by
  have ht1' : 0 < t - 1 := by omega
  have ht1 : 0 < (t - 1) ^ 8 := by positivity
  have hlo : (a1 + 1) * (t - 1) ^ 8 < a1 * t ^ 8 + c1 * t ^ 7 := by
    have h8 : 8 * ((a1 * t ^ 8 + c1 * t ^ 7) - (a1 + 1) * (t - 1) ^ 8) =
        (t + p) * (t ^ 8 - (t - 1) ^ 8) + 4 * (t + q) * t ^ 7 - 8 * (t - 1) ^ 8 := by
      linear_combination (t ^ 8 - (t - 1) ^ 8) * ha1 + 4 * t ^ 7 * hc1
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : (t + p) * (t ^ 8 - (t - 1) ^ 8) + 4 * (t + q) * t ^ 7 - 8 * (t - 1) ^ 8 =
        4 * u ^ 8 + (1316 + 8 * p + 4 * q) * u ^ 7 + (189112 + 2212 * p + 1120 * q) * u ^ 6 +
        (15505658 + 262136 * p + 134400 * q) * u ^ 5 +
        (793483096 + 17259130 * p + 8960000 * q) * u ^ 4 +
        (25954127780 + 681844856 * p + 358400000 * q) * u ^ 3 +
        (529952331784 + 16163174692 * p + 8601600000 * q) * u ^ 2 +
        (6176564174783 + 212871946568 * p + 114688000000 * q) * u +
        (31461955496912 + 1201590739519 * p + 655360000000 * q) := by
      dsimp [u]; ring
    have hpos : 0 < 4 * u ^ 8 + (1316 + 8 * p + 4 * q) * u ^ 7 +
        (189112 + 2212 * p + 1120 * q) * u ^ 6 +
        (15505658 + 262136 * p + 134400 * q) * u ^ 5 +
        (793483096 + 17259130 * p + 8960000 * q) * u ^ 4 +
        (25954127780 + 681844856 * p + 358400000 * q) * u ^ 3 +
        (529952331784 + 16163174692 * p + 8601600000 * q) * u ^ 2 +
        (6176564174783 + 212871946568 * p + 114688000000 * q) * u +
        (31461955496912 + 1201590739519 * p + 655360000000 * q) := by
      have : 0 ≤ 1316 + 8 * p + 4 * q := by omega
      have : 0 ≤ 189112 + 2212 * p + 1120 * q := by omega
      have : 0 ≤ 15505658 + 262136 * p + 134400 * q := by omega
      have : 0 ≤ 793483096 + 17259130 * p + 8960000 * q := by omega
      have : 0 ≤ 25954127780 + 681844856 * p + 358400000 * q := by omega
      have : 0 ≤ 529952331784 + 16163174692 * p + 8601600000 * q := by omega
      have : 0 ≤ 6176564174783 + 212871946568 * p + 114688000000 * q := by omega
      have : 0 < 31461955496912 + 1201590739519 * p + 655360000000 * q := by omega
      positivity
    linarith
  have hhi : a1 * t ^ 8 + (c1 + 1) * t ^ 7 < (a1 + 2) * (t - 1) ^ 8 := by
    have h8 : 8 * ((a1 + 2) * (t - 1) ^ 8 - (a1 * t ^ 8 + (c1 + 1) * t ^ 7)) =
        16 * (t - 1) ^ 8 - (t + p) * (t ^ 8 - (t - 1) ^ 8) - 4 * (t + q + 2) * t ^ 7 := by
      linear_combination -(t ^ 8 - (t - 1) ^ 8) * ha1 - 4 * t ^ 7 * hc1
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : 16 * (t - 1) ^ 8 - (t + p) * (t ^ 8 - (t - 1) ^ 8) - 4 * (t + q + 2) * t ^ 7 =
        4 * u ^ 8 + (1172 - 8 * p - 4 * q) * u ^ 7 + (149352 - 2212 * p - 1120 * q) * u ^ 6 +
        (10800454 - 262136 * p - 134400 * q) * u ^ 5 +
        (484123864 - 17259130 * p - 8960000 * q) * u ^ 4 +
        (13749513372 - 681844856 * p - 358400000 * q) * u ^ 3 +
        (241043070680 - 16163174692 * p - 8601600000 * q) * u ^ 2 +
        (2376844252673 - 212871946568 * p - 114688000000 * q) * u +
        (10043398586936 - 1201590739519 * p - 655360000000 * q) := by
      dsimp [u]; ring
    have hpos : 0 < 4 * u ^ 8 + (1172 - 8 * p - 4 * q) * u ^ 7 +
        (149352 - 2212 * p - 1120 * q) * u ^ 6 +
        (10800454 - 262136 * p - 134400 * q) * u ^ 5 +
        (484123864 - 17259130 * p - 8960000 * q) * u ^ 4 +
        (13749513372 - 681844856 * p - 358400000 * q) * u ^ 3 +
        (241043070680 - 16163174692 * p - 8601600000 * q) * u ^ 2 +
        (2376844252673 - 212871946568 * p - 114688000000 * q) * u +
        (10043398586936 - 1201590739519 * p - 655360000000 * q) := by
      have : 0 ≤ 1172 - 8 * p - 4 * q := by omega
      have : 0 ≤ 149352 - 2212 * p - 1120 * q := by omega
      have : 0 ≤ 10800454 - 262136 * p - 134400 * q := by omega
      have : 0 ≤ 484123864 - 17259130 * p - 8960000 * q := by omega
      have : 0 ≤ 13749513372 - 681844856 * p - 358400000 * q := by omega
      have : 0 ≤ 241043070680 - 16163174692 * p - 8601600000 * q := by omega
      have : 0 ≤ 2376844252673 - 212871946568 * p - 114688000000 * q := by omega
      have : 0 < 10043398586936 - 1201590739519 * p - 655360000000 * q := by omega
      positivity
    linarith
  have hge : a1 + 1 ≤ a0 := by
    by_contra! hlt
    have : (a0 + 1) * (t - 1) ^ 8 ≤ (a1 + 1) * (t - 1) ^ 8 :=
      mul_le_mul_of_nonneg_right (by omega) ht1.le
    linarith
  have hle : a0 ≤ a1 + 1 := by
    by_contra! hgt
    have : (a1 + 2) * (t - 1) ^ 8 ≤ a0 * (t - 1) ^ 8 :=
      mul_le_mul_of_nonneg_right (by omega) ht1.le
    linarith
  omega

private lemma outer_a3_eq {t a2 c2 a3 p q : ℤ} (ht : 40 ≤ t)
    (hplo : -10 ≤ p) (hphi : p ≤ -7) (hqlo : 3 ≤ q) (hqhi : q ≤ 7)
    (ha2 : 8 * a2 = t + 1 + p) (hc2 : 2 * c2 = t + 1 + q)
    (h1 : a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 < (a3 + 1) * (t + 2) ^ 8)
    (h2 : a3 * (t + 2) ^ 8 < a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7) :
    a3 = a2 - 1 := by
  have ht2 : 0 < (t + 2) ^ 8 := by positivity
  have hlo : (a2 - 1) * (t + 2) ^ 8 < a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 := by
    have h8 : 8 * ((a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7) - (a2 - 1) * (t + 2) ^ 8) =
        8 * (t + 2) ^ 8 - (t + 1 + p) * ((t + 2) ^ 8 - (t + 1) ^ 8) +
        4 * (t + 1 + q) * (t + 1) ^ 7 := by
      linear_combination -((t + 2) ^ 8 - (t + 1) ^ 8) * ha2 + 4 * (t + 1) ^ 7 * hc2
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : 8 * (t + 2) ^ 8 - (t + 1 + p) * ((t + 2) ^ 8 - (t + 1) ^ 8) +
        4 * (t + 1 + q) * (t + 1) ^ 7 =
        4 * u ^ 8 + (1348 - 8 * p + 4 * q) * u ^ 7 + (198772 - 2324 * p + 1148 * q) * u ^ 6 +
        (16750846 - 289352 * p + 141204 * q) * u ^ 5 +
        (882367654 - 20015450 * p + 9648940 * q) * u ^ 4 +
        (29750259700 - 830761736 * p + 395606540 * q) * u ^ 3 +
        (626985537268 - 20689970084 * p + 9731920884 * q) * u ^ 2 +
        (7551427852393 - 286280474936 * p + 133002918748 * q) * u +
        (39794119428717 - 1697726767295 * p + 779017095524 * q) := by
      dsimp [u]; ring
    have hpos : 0 < 4 * u ^ 8 + (1348 - 8 * p + 4 * q) * u ^ 7 +
        (198772 - 2324 * p + 1148 * q) * u ^ 6 +
        (16750846 - 289352 * p + 141204 * q) * u ^ 5 +
        (882367654 - 20015450 * p + 9648940 * q) * u ^ 4 +
        (29750259700 - 830761736 * p + 395606540 * q) * u ^ 3 +
        (626985537268 - 20689970084 * p + 9731920884 * q) * u ^ 2 +
        (7551427852393 - 286280474936 * p + 133002918748 * q) * u +
        (39794119428717 - 1697726767295 * p + 779017095524 * q) := by
      have : 0 ≤ 1348 - 8 * p + 4 * q := by omega
      have : 0 ≤ 198772 - 2324 * p + 1148 * q := by omega
      have : 0 ≤ 16750846 - 289352 * p + 141204 * q := by omega
      have : 0 ≤ 882367654 - 20015450 * p + 9648940 * q := by omega
      have : 0 ≤ 29750259700 - 830761736 * p + 395606540 * q := by omega
      have : 0 ≤ 626985537268 - 20689970084 * p + 9731920884 * q := by omega
      have : 0 ≤ 7551427852393 - 286280474936 * p + 133002918748 * q := by omega
      have : 0 < 39794119428717 - 1697726767295 * p + 779017095524 * q := by omega
      positivity
    linarith
  have hhi : a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7 < a2 * (t + 2) ^ 8 := by
    have h8 : 8 * (a2 * (t + 2) ^ 8 - (a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7)) =
        (t + 1 + p) * ((t + 2) ^ 8 - (t + 1) ^ 8) - 4 * (t + 1 + q + 2) * (t + 1) ^ 7 := by
      linear_combination ((t + 2) ^ 8 - (t + 1) ^ 8) * ha2 - 4 * (t + 1) ^ 7 * hc2
    set u : ℤ := t - 40
    have hu : 0 ≤ u := by omega
    have hdiff : (t + 1 + p) * ((t + 2) ^ 8 - (t + 1) ^ 8) - 4 * (t + 1 + q + 2) * (t + 1) ^ 7 =
        4 * u ^ 8 + (1332 + 8 * p - 4 * q) * u ^ 7 + (194068 + 2324 * p - 1148 * q) * u ^ 6 +
        (16158170 + 289352 * p - 141204 * q) * u ^ 5 +
        (840884226 + 20015450 * p - 9648940 * q) * u ^ 4 +
        (28008199156 + 830761736 * p - 395606540 * q) * u ^ 3 +
        (583093731620 + 20689970084 * p - 9731920884 * q) * u ^ 2 +
        (6937083637983 + 286280474936 * p - 133002918748 * q) * u +
        (36109062351563 + 1697726767295 * p - 779017095524 * q) := by
      dsimp [u]; ring
    have hpos : 0 < 4 * u ^ 8 + (1332 + 8 * p - 4 * q) * u ^ 7 +
        (194068 + 2324 * p - 1148 * q) * u ^ 6 +
        (16158170 + 289352 * p - 141204 * q) * u ^ 5 +
        (840884226 + 20015450 * p - 9648940 * q) * u ^ 4 +
        (28008199156 + 830761736 * p - 395606540 * q) * u ^ 3 +
        (583093731620 + 20689970084 * p - 9731920884 * q) * u ^ 2 +
        (6937083637983 + 286280474936 * p - 133002918748 * q) * u +
        (36109062351563 + 1697726767295 * p - 779017095524 * q) := by
      have : 0 ≤ 1332 + 8 * p - 4 * q := by omega
      have : 0 ≤ 194068 + 2324 * p - 1148 * q := by omega
      have : 0 ≤ 16158170 + 289352 * p - 141204 * q := by omega
      have : 0 ≤ 840884226 + 20015450 * p - 9648940 * q := by omega
      have : 0 ≤ 28008199156 + 830761736 * p - 395606540 * q := by omega
      have : 0 ≤ 583093731620 + 20689970084 * p - 9731920884 * q := by omega
      have : 0 ≤ 6937083637983 + 286280474936 * p - 133002918748 * q := by omega
      have : 0 < 36109062351563 + 1697726767295 * p - 779017095524 * q := by omega
      positivity
    linarith
  have hge : a2 - 1 ≤ a3 := by
    by_contra! hlt
    have : (a3 + 1) * (t + 2) ^ 8 ≤ (a2 - 1) * (t + 2) ^ 8 :=
      mul_le_mul_of_nonneg_right (by omega) ht2.le
    linarith
  have hle : a3 ≤ a2 - 1 := by
    by_contra! hgt
    have : a2 * (t + 2) ^ 8 ≤ a3 * (t + 2) ^ 8 :=
      mul_le_mul_of_nonneg_right (by omega) ht2.le
    linarith
  omega

private lemma j_eq_one {r1 s1 r2 s2 k1 l1 k2 l2 : ℤ}
    (hr1lo : 0 ≤ r1) (hs1lo : 0 ≤ s1) (hr2lo : 0 ≤ r2) (hs2lo : 0 ≤ s2)
    (hj1lo : 1 ≤ r1 + s1) (hjeq : r1 + s1 = r2 + s2)
    (hd1lo : 0 ≤ r1 - s1) (hd1hi : r1 - s1 ≤ 2)
    (hd2lo : 0 ≤ r2 - s2) (hd2hi : r2 - s2 ≤ 2)
    (hk1hi : k1 ≤ 4) (hl1lo : 1 ≤ l1) (hk2lo : -4 ≤ k2) (hl2hi : l2 ≤ 8)
    (hmain_eq : 9 * (r1 + s1) + 4 * ((r2 - s2) - (r1 - s1)) = (k1 - l1) - (k2 - l2))
    (hd1_2_neg : r1 - s1 = 2 → k1 + l1 ≤ -2) :
    r1 = 1 ∧ s1 = 0 ∧ r2 = 1 ∧ s2 = 0 := by
  by_cases h2 : r1 - s1 = 2
  · have := hd1_2_neg h2
    omega
  · omega

private lemma large_base_impossible
    {t a0 a1 c1 e1 g1 m1 a2 c2 e2 g2 m2 a3
     k1 r1 l1 s1 v1 z1 k2 r2 u2 w2 l2 s2 l0 k3 : ℤ}
    (ht : 270 ≤ t)
    (ha10 : 0 < a1) (ha1 : a1 ≤ t - 8) (hc10 : 0 ≤ c1) (hc1 : c1 < t)
    (he10 : 0 ≤ e1) (he1 : e1 < t) (hg10 : 0 ≤ g1) (hg1 : g1 < t)
    (hm10 : 0 ≤ m1) (hm1 : m1 < t)
    (ha20 : 0 < a2) (ha2 : a2 ≤ t - 8) (hc20 : 0 ≤ c2) (hc2 : c2 < t + 1)
    (he20 : 0 ≤ e2) (he2 : e2 < t + 1) (hg20 : 0 ≤ g2) (hg2 : g2 < t + 1)
    (hm20 : 0 ≤ m2) (hm2 : m2 < t + 1)
    (hk1lo : -4 ≤ k1) (hk1hi : k1 ≤ 4) (hr1lo : 0 ≤ r1) (hr1hi : r1 ≤ 4)
    (hl1lo : 0 ≤ l1) (hl1hi : l1 ≤ 8) (hs1lo : 0 ≤ s1) (hs1hi : s1 ≤ 4)
    (hk2lo : -4 ≤ k2) (hk2hi : k2 ≤ 4) (hr2lo : 0 ≤ r2) (hr2hi : r2 ≤ 4)
    (hl2lo : 0 ≤ l2) (hl2hi : l2 ≤ 8) (hs2lo : 0 ≤ s2) (hs2hi : s2 ≤ 4)
    (hl0lo : 0 ≤ l0) (hl0hi : l0 ≤ 8) (hk3lo : -4 ≤ k3) (hk3hi : k3 ≤ 4)
    (h1u : 4 * a1 + c1 = r1 * t + k1) (h1l : 4 * a1 - c1 = s1 * t - l1)
    (h2u : 4 * a2 + c2 = r2 * (t + 1) + k2) (h2l : 4 * a2 - c2 = s2 * (t + 1) - l2)
    (hm1_eq : 2 * a1 - 2 * c1 + 2 * e1 - 2 * g1 + m1 - a2 = k2 * (t + 1))
    (hm2_eq : 2 * a2 + 2 * c2 + 2 * e2 + 2 * g2 + m2 - a1 = l1 * t)
    (hu2_eq : 16 * a1 - 9 * c1 + 4 * e1 - g1 + 6 * a2 - e2 - (r2 + 4 * k2) = u2 * (t + 1))
    (hv1_eq : 16 * a2 + 9 * c2 + 4 * e2 + g2 + 6 * a1 - e1 + (s1 + 4 * l1) = v1 * t)
    (hw2_eq : 14 * a2 - 3 * e2 - g2 - 3 * r2 - 6 * k2 + u2 = w2 * (t + 1))
    (hz1_eq : 14 * a1 - 3 * e1 + g1 + 3 * s1 + 6 * l1 - v1 = z1 * t)
    (hm0_eq : 2 * a1 + 2 * c1 + 2 * e1 + 2 * g1 + m1 - a0 = l0 * (t - 1))
    (hm3_eq : 2 * a2 - 2 * c2 + 2 * e2 - 2 * g2 + m2 - a3 = k3 * (t + 2))
    (hcross1 : a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (hcross2 : a1 * t ^ 8 + c1 * t ^ 7 < a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7)
    (ha0_1 : a1 * t ^ 8 + c1 * t ^ 7 < (a0 + 1) * (t - 1) ^ 8)
    (ha0_2 : a0 * (t - 1) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (ha3_1 : a2 * (t + 1) ^ 8 + c2 * (t + 1) ^ 7 < (a3 + 1) * (t + 2) ^ 8)
    (ha3_2 : a3 * (t + 2) ^ 8 < a2 * (t + 1) ^ 8 + (c2 + 1) * (t + 1) ^ 7) :
    False := by
  obtain ⟨ha1_8, hc1_2, hj1lo, hj1hi, _, hd1hi⟩ :=
    middle_base_params (by linarith only [ht]) ha10 (by linarith only [ha1]) hc10 hc1
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi h1u h1l
  obtain ⟨ha2_8, hc2_2, hj2lo, hj2hi, _, hd2hi⟩ :=
    middle_base_params (by linarith only [ht]) ha20 (by linarith only [ha2]) hc20 hc2
      hk2lo hk2hi hr2lo hr2hi hl2lo hl2hi hs2lo hs2hi h2u h2l
  have hd1lo : 0 ≤ r1 - s1 := by
    by_contra! hlt
    have h1 : (r1 - s1) * t ≤ -1 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
    linarith only [h1, hc1_2, hc10, hk1hi, hl1hi, ht]
  have hd2lo : 0 ≤ r2 - s2 := by
    by_contra! hlt
    have h1 : (r2 - s2) * (t + 1) ≤ -1 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
    linarith only [h1, hc2_2, hc20, hk2hi, hl2hi, ht]
  obtain ⟨hdlo, hdhi, hlinlo, hlinhi⟩ :=
    leading_diff_bounds (by linarith only [ht]) hc10 hc1 ha20 ha2 hc20 hc2 hcross1 hcross2
  have hdiff8 : 8 * (a1 - a2) =
      (r1 + s1 - (r2 + s2)) * t - (r2 + s2) + (k1 - l1 - (k2 - l2)) := by
    linarith only [ha1_8, ha2_8]
  have hjeq : r1 + s1 = r2 + s2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (r1 + s1 - (r2 + s2)) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
      linarith only [h1, hdiff8, hdlo, hj2lo, hk1hi, hl1lo, hk2lo, hl2hi, ht]
    · have h1 : 1 * t ≤ (r1 + s1 - (r2 + s2)) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht])
      linarith only [h1, hdiff8, hdhi, hj2hi, hk1lo, hl1hi, hk2hi, hl2lo, ht]
  have hlin_scaled : (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t =
      2 * ((a1 - a2) * t - (8 * a2 + c2 - c1)) +
      (2 * (r2 + s2) + (r2 - s2) + 3 * k2 - l2 - k1 - l1) := by
    linarith only [ha2_8, hc1_2, hc2_2]
  have hlin_zero : 2 * (a1 - a2) = 2 * (r2 + s2) + (r2 - s2) - (r1 - s1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht])
      linarith only [h1, hlin_scaled, hlinlo, hj2lo, hd2lo, hk2lo, hl2hi, hk1hi, hl1hi, ht]
    · have h1 : 1 * t ≤ (2 * (a1 - a2) - (2 * (r2 + s2) + (r2 - s2) - (r1 - s1))) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht])
      linarith only [h1, hlin_scaled, hlinhi, hj2hi, hd2hi, hk2hi, hl2lo, hk1lo, hl1lo, ht]
  have hmain_eq : 9 * (r1 + s1) + 4 * ((r2 - s2) - (r1 - s1)) = (k1 - l1) - (k2 - l2) := by
    rw [← hjeq] at hdiff8 hlin_zero
    linarith only [hdiff8, hlin_zero]
  have hl1_pos : 1 ≤ l1 := by
    by_contra! hlt
    have hl10 : l1 = 0 := by linarith only [hl1lo, hlt]
    rw [hl10] at hm2_eq
    have ha2_le8 : a2 ≤ 8 := by linarith only [hm2_eq, hc20, he20, hg20, hm20, hdhi]
    have hmul : 1 * (t + 1) ≤ (r2 + s2) * (t + 1) :=
      mul_le_mul_of_nonneg_right hj2lo (by linarith only [ht])
    linarith only [ha2_8, ha2_le8, hmul, hk2lo, hl2hi, ht]
  have hd1_2_neg : r1 - s1 = 2 → k1 + l1 ≤ -2 := by
    intro h
    rw [h] at hc1_2
    linarith only [hc1_2, hc1]
  have hj1 : r1 = 1 ∧ s1 = 0 ∧ r2 = 1 ∧ s2 = 0 :=
    j_eq_one hr1lo hs1lo hr2lo hs2lo hj1lo hjeq hd1lo hd1hi hd2lo hd2hi
      hk1hi hl1_pos hk2lo hl2hi hmain_eq hd1_2_neg
  rcases hj1 with ⟨rfl, rfl, rfl, rfl⟩
  have ha12_1 : a1 - a2 = 1 := by linarith only [hlin_zero]
  have hkl_9 : (k1 - l1) - (k2 - l2) = 9 := by linarith only [hmain_eq]
  have hu2_scaled : 4 * u2 * (t + 1) = -7 * t + 16 * e1 - 4 * g1 - 4 * e2 +
      (-10 * k1 - 26 * l1 - 13 * k2 - 3 * l2 - 1) := by
    linarith only [hu2_eq, ha1_8, hc1_2, ha2_8]
  have hu2_lo : -4 ≤ u2 := by
    by_contra! hlt
    have h1 : 4 * u2 * (t + 1) ≤ -20 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, hu2_scaled, he10, hg1, he2, hk1hi, hl1hi, hk2hi, hl2hi, ht]
  have hu2_hi : u2 ≤ 2 := by
    by_contra! hgt
    have h1 : 12 * (t + 1) ≤ 4 * u2 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, hu2_scaled, he1, hg10, he20, hk1lo, hl1_pos, hk2lo, hl2lo, ht]
  have hv1_scaled : 4 * v1 * t = 29 * t + 16 * e2 + 4 * g2 - 4 * e1 +
      (26 + 3 * k1 + 13 * l1 + 26 * k2 + 10 * l2) := by
    linarith only [hv1_eq, ha1_8, ha2_8, hc2_2]
  have hv1_lo : 6 ≤ v1 := by
    by_contra! hlt
    have h1 : 4 * v1 * t ≤ 20 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hv1_scaled, he20, hg20, he1, hk1lo, hl1_pos, hk2lo, hl2lo, ht]
  have hv1_hi : v1 ≤ 12 := by
    by_contra! hgt
    have h1 : 52 * t ≤ 4 * v1 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hv1_scaled, he2, hg2, he10, hk1hi, hl1hi, hk2hi, hl2hi, ht]
  have hz1_scaled : 4 * z1 * t = 7 * t - 12 * e1 + 4 * g1 + (7 * k1 + 17 * l1 - 4 * v1) := by
    linarith only [hz1_eq, ha1_8]
  have hz1_lo : -1 ≤ z1 := by
    by_contra! hlt
    have h1 : 4 * z1 * t ≤ -8 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hz1_scaled, he1, hg10, hk1lo, hl1_pos, hv1_hi, ht]
  have hz1_hi : z1 ≤ 2 := by
    by_contra! hgt
    have h1 : 12 * t ≤ 4 * z1 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hz1_scaled, he10, hg1, hk1hi, hl1hi, hv1_lo, ht]
  have hw2_scaled : 4 * w2 * (t + 1) = 7 * (t + 1) - 12 * e2 - 4 * g2 +
      (-17 * k2 - 7 * l2 - 12 + 4 * u2) := by
    linarith only [hw2_eq, ha2_8]
  have hw2_lo : -2 ≤ w2 := by
    by_contra! hlt
    have h1 : 4 * w2 * (t + 1) ≤ -12 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, hw2_scaled, he2, hg2, hk2hi, hl2hi, hu2_lo, ht]
  have hw2_hi : w2 ≤ 1 := by
    by_contra! hgt
    have h1 : 8 * (t + 1) ≤ 4 * w2 * (t + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t + 1)
    linarith only [h1, hw2_scaled, he20, hg20, hk2lo, hl2lo, hu2_hi, ht]
  have hu2_hz1 : (e1 - e2) - 3 * l1 - 4 * k2 - v1 - u2 - 7 = (u2 + z1) * t := by
    linarith only [hu2_eq, hz1_eq, h1l, ha12_1]
  have hv1_hw2 : -(e1 - e2) + 4 * l1 + 3 * k2 + u2 - w2 + 12 = (v1 + w2 - 9) * t := by
    linarith only [hv1_eq, hw2_eq, h2u, ha12_1]
  have hsum_uvwz : (l1 - k2 + 5) - (v1 + w2) = (u2 + z1 + v1 + w2 - 9) * t := by
    linarith only [hu2_hz1, hv1_hw2]
  have huvwz_9 : u2 + z1 + v1 + w2 = 9 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (u2 + z1 + v1 + w2 - 9) * t ≤ -1 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
      linarith only [h1, hsum_uvwz, hl1_pos, hk2hi, hv1_hi, hw2_hi, ht]
    · have h1 : 1 * t ≤ (u2 + z1 + v1 + w2 - 9) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
      linarith only [h1, hsum_uvwz, hl1hi, hk2lo, hv1_lo, hw2_lo, ht]
  have hlk_vw : l1 - k2 + 5 = v1 + w2 := by
    rw [huvwz_9] at hsum_uvwz
    linarith only [hsum_uvwz]
  have hC_lo : -1 ≤ u2 + z1 := by
    by_contra! hlt
    have h1 : (u2 + z1) * t ≤ -2 * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hu2_hz1, he10, he2, hl1hi, hk2hi, hv1_hi, hu2_hi, ht]
  have hC_hi : u2 + z1 ≤ 1 := by
    by_contra! hgt
    have h1 : 2 * t ≤ (u2 + z1) * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
    linarith only [h1, hu2_hz1, he1, he20, hl1_pos, hk2lo, hv1_lo, hu2_lo, ht]
  have hC_cases : u2 + z1 = 1 ∨ u2 + z1 = -1 ∨ u2 + z1 = 0 := by
    clear * - hC_lo hC_hi
    omega
  rcases hC_cases with hC1 | hCm1 | hC0
  · have hl1_k2 : l1 - k2 = 3 := by linarith only [hC1, huvwz_9, hlk_vw]
    have hk2_ge : -2 ≤ k2 := by linarith only [hl1_pos, hl1_k2]
    have hu2_ge : -1 ≤ u2 := by linarith only [hC1, hz1_hi]
    have hv1_ge : 7 ≤ v1 := by linarith only [hC1, huvwz_9, hw2_hi]
    rw [hC1] at hu2_hz1
    linarith only [hu2_hz1, he1, he20, hl1_k2, hk2_ge, hu2_ge, hv1_ge]
  · have hl1_k2 : l1 - k2 = 5 := by linarith only [hCm1, huvwz_9, hlk_vw]
    have hk2_le : k2 ≤ -1 := by linarith only [hkl_9, hk1hi, hl2hi, hl1_k2]
    have hu2_le : u2 ≤ 0 := by linarith only [hCm1, hz1_lo]
    have hv1_le : v1 ≤ 12 := hv1_hi
    have he12_eq : e1 - e2 = -t + (3 * l1 + 4 * k2 + v1 + u2 + 7) := by
      rw [hCm1] at hu2_hz1
      linarith only [hu2_hz1]
    have he1_le : e1 ≤ 3 * l1 + 4 * k2 + v1 + u2 + 7 := by linarith only [he12_eq, he2]
    have he2_ge : t - e2 ≤ 3 * l1 + 4 * k2 + v1 + u2 + 7 := by linarith only [he12_eq, he10]
    have hEqA : 8 * m1 - 32 * e1 = (8 * (k2 + 2 * z1) - 21) * t +
        (9 * k2 - 22 * k1 - 58 * l1 - l2 + 1 + 16 * v1) := by
      linarith only [hm1_eq, hz1_eq, ha1_8, ha2_8, hc1_2]
    have hA_eq : k2 + 2 * z1 = 3 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (8 * (k2 + 2 * z1) - 21) * t ≤ -5 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hEqA, hm10, he1_le, hkl_9, hl1_k2, hk2_le, hk1lo, hv1_le, hu2_le, ht]
      · have h1 : 11 * t ≤ (8 * (k2 + 2 * z1) - 21) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hEqA, hm1, he10, hkl_9, hl1_k2, hk2_le, hk1hi, hv1_lo, ht]
    have hEqB : 8 * m2 + 32 * (t - e2) = (8 * (l1 + 2 * w2) - 5) * t +
        (16 * w2 + 10 + k1 - l1 + 58 * k2 + 22 * l2 - 16 * u2) := by
      linarith only [hm2_eq, hw2_eq, ha1_8, ha2_8, hc2_2]
    have hB_eq : l1 + 2 * w2 = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (8 * (l1 + 2 * w2) - 5) * t ≤ -5 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hEqB, hm20, he2, hkl_9, hl1_k2, hk2_le, hk1hi, hl2hi, hw2_hi, hu2_lo, ht]
      · have h1 : 11 * t ≤ (8 * (l1 + 2 * w2) - 5) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hEqB, hm2, he2_ge, hkl_9, hl1_k2, huvwz_9, hCm1, hk2_le, hk1hi, hw2_lo, hu2_le, ht]
    clear * - hl1_k2 hA_eq hB_eq
    omega
  · have hl1_k2 : l1 - k2 = 4 := by linarith only [hC0, huvwz_9, hlk_vw]
    have hk2_le : k2 ≤ -1 := by linarith only [hkl_9, hk1hi, hl2hi, hl1_k2]
    have hm2_scaled : 8 * m2 = (8 * l1 - 9) * t - 16 * e2 - 16 * g2 +
        (k1 - l1 - 10 * k2 - 6 * l2 - 10) := by
      linarith only [hm2_eq, ha1_8, ha2_8, hc2_2]
    have hl1_ge2 : 2 ≤ l1 := by
      by_contra! hlt
      have hl1_1 : l1 = 1 := by linarith only [hl1_pos, hlt]
      have hk2_m3 : k2 = -3 := by linarith only [hl1_1, hl1_k2]
      rw [hl1_1, hk2_m3] at hm2_scaled hkl_9
      linarith only [hm2_scaled, hm20, he20, hg20, hk1hi, hkl_9, ht]
    have hk2_ge : -2 ≤ k2 := by linarith only [hl1_ge2, hl1_k2]
    have he12_val : e1 - e2 = 16 + 3 * l1 + 4 * k2 - z1 - w2 := by
      rw [hC0] at hu2_hz1
      linarith only [hu2_hz1, hC0, huvwz_9]
    have hg12_val : g1 + g2 = (z1 - w2) * t + (40 + 3 * l1 + 6 * k2 - 4 * z1 - 5 * w2) := by
      linarith only [hz1_eq, hw2_eq, ha12_1, he12_val, hC0, huvwz_9]
    have hlk_t : (l1 - k2) * t = 4 * t := by rw [hl1_k2]
    have hm12_diff : m1 - m2 = (2 * (z1 - w2) - 2) * t + (63 + 9 * k2 - 6 * z1 - 8 * w2) := by
      linarith only [hm1_eq, hm2_eq, ha12_1, hc1_2, hc2_2, hkl_9, hl1_k2, hlk_t, he12_val, hg12_val]
    have hzw_1 : z1 - w2 = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (2 * (z1 - w2) - 2) * t ≤ -2 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hlt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hm12_diff, hm10, hm2, hk2_le, hz1_lo, hw2_lo, ht]
      · have h1 : 2 * t ≤ (2 * (z1 - w2) - 2) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hgt]) (by linarith only [ht] : 0 ≤ t)
        linarith only [h1, hm12_diff, hm1, hm20, hk2_ge, hz1_hi, hw2_hi, ht]
    have ha0_eq : a0 = a1 + 1 :=
      outer_a0_eq (p := k1 - l1) (q := k1 + l1) (by linarith only [ht])
        (by linarith only [hkl_9, hl1_k2, hk2_ge, hl2hi])
        (by linarith only [hk1hi, hl1_ge2])
        (by linarith only [hkl_9, hl1_k2, hk2_ge, hl2hi])
        (by linarith only [hk1hi, hl1_k2, hk2_le])
        (by linarith only [ha1_8]) (by linarith only [hc1_2]) ha0_1 ha0_2
    have ha3_eq : a3 = a2 - 1 :=
      outer_a3_eq (p := k2 - l2) (q := k2 + l2) (by linarith only [ht])
        (by linarith only [hk2_ge, hl2hi])
        (by linarith only [hkl_9, hk1hi, hl1_ge2])
        (by linarith only [hkl_9, hk1hi, hl1_k2, hk2_ge])
        (by linarith only [hk2_le, hl2hi])
        (by linarith only [ha2_8]) (by linarith only [hc2_2]) ha3_1 ha3_2
    have hzw_t : (z1 - w2) * t = 1 * t := by rw [hzw_1]
    have houter : (l0 - k3 - 4) * t = 224 + 45 * k2 - 36 * w2 + l0 + 2 * k3 := by
      linarith only [hm0_eq, hm1_eq, hm2_eq, hm3_eq, ha0_eq, ha3_eq, ha12_1,
        hc1_2, hc2_2, hkl_9, hl1_k2, hlk_t, hg12_val, hzw_1, hzw_t]
    have hpos : 1 ≤ l0 - k3 - 4 := by
      by_contra! hle
      have h1 : (l0 - k3 - 4) * t ≤ 0 * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hle]) (by linarith only [ht] : 0 ≤ t)
      linarith only [h1, houter, hk2_ge, hw2_hi, hl0lo, hk3lo]
    have hge : 1 * t ≤ (l0 - k3 - 4) * t :=
      mul_le_mul_of_nonneg_right hpos (by linarith only [ht] : 0 ≤ t)
    linarith only [hge, houter, hk2_le, hw2_lo, hl0hi, hk3hi, ht]

private def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allLt f n

private lemma allLt_spec {f : ℕ → Bool} {n k : ℕ} (h : allLt f n = true) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true] at h
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 (by omega)

private def isPal9 (B n : ℕ) : Bool :=
  let d0 := n % B
  let q1 := n / B
  let d1 := q1 % B
  let q2 := q1 / B
  let d2 := q2 % B
  let q3 := q2 / B
  let d3 := q3 % B
  let q4 := q3 / B
  let q5 := q4 / B
  let d5 := q5 % B
  let q6 := q5 / B
  let d6 := q6 % B
  let q7 := q6 / B
  let d7 := q7 % B
  let d8 := q7 / B
  0 < d8 && d8 < B && d0 == d8 && d1 == d7 && d2 == d6 && d3 == d5

private lemma isPal9_of_form {B a c e g m n : ℕ}
    (ha0 : 0 < a) (ha : a < B) (hc : c < B) (he : e < B) (hg : g < B) (hm : m < B)
    (hn : n = a * (B ^ 8 + 1) + c * (B ^ 7 + B) + e * (B ^ 6 + B ^ 2) +
      g * (B ^ 5 + B ^ 3) + m * B ^ 4) :
    isPal9 B n = true := by
  have hB : 0 < B := lt_trans ha0 ha
  have h0 : n = a + B * (c + B * (e + B * (g + B * (m + B * (g + B * (e + B * (c + B * a))))))) := by
    rw [hn]; ring
  have hd0 : n % B = a := by
    rw [h0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hq1 : n / B = c + B * (e + B * (g + B * (m + B * (g + B * (e + B * (c + B * a)))))) := by
    rw [h0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
  have hd1 : (n / B) % B = c := by
    rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hq2 : (n / B) / B = e + B * (g + B * (m + B * (g + B * (e + B * (c + B * a))))) := by
    rw [hq1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]
  have hd2 : ((n / B) / B) % B = e := by
    rw [hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hq3 : ((n / B) / B) / B = g + B * (m + B * (g + B * (e + B * (c + B * a)))) := by
    rw [hq2, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt he, zero_add]
  have hd3 : (((n / B) / B) / B) % B = g := by
    rw [hq3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have hq4 : (((n / B) / B) / B) / B = m + B * (g + B * (e + B * (c + B * a))) := by
    rw [hq3, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hg, zero_add]
  have hq5 : ((((n / B) / B) / B) / B) / B = g + B * (e + B * (c + B * a)) := by
    rw [hq4, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hm, zero_add]
  have hd5 : (((((n / B) / B) / B) / B) / B) % B = g := by
    rw [hq5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have hq6 : (((((n / B) / B) / B) / B) / B) / B = e + B * (c + B * a) := by
    rw [hq5, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hg, zero_add]
  have hd6 : ((((((n / B) / B) / B) / B) / B) / B) % B = e := by
    rw [hq6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have hq7 : ((((((n / B) / B) / B) / B) / B) / B) / B = c + B * a := by
    rw [hq6, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt he, zero_add]
  have hd7 : (((((((n / B) / B) / B) / B) / B) / B) / B) % B = c := by
    rw [hq7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hd8 : (((((((n / B) / B) / B) / B) / B) / B) / B) / B = a := by
    rw [hq7, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]
  simp [isPal9, hd0, hd1, hd2, hd3, hd5, hd6, hd7, hd8, ha0, ha]

private def checkE1 (tm1 tp1 tp2 c8 c7 c6 c5 c4 a1 c1 g1 hem a3lo a3hi baseMod elo len : ℕ) : Bool :=
  allLt (fun step =>
    let e1 := elo + step
    let r := (baseMod + 36 * e1) % tp2
    if r != a3lo && r != a3hi then true
    else
      let m1 := hem - 2 * e1
      let n := a1 * c8 + c1 * c7 + e1 * c6 + g1 * c5 + m1 * c4
      !(isPal9 tm1 n && isPal9 tp1 n && isPal9 tp2 n)) len

private def checkA0A2K (t tm1 tp1 tp2 c8 c7 c6 c5 c4 a1 c1 a0 a2 a3lo a3hi k2s : ℕ) : Bool :=
  let k2t := k2s * tp1
  let rhsG := k2t + a2 + 4 * c1
  let rhsS := 4 * tp1 + 4 * a1
  let c1mod := 10 * tp2 - 130
  let g1mod := 4 * tp2 - 40
  allLt (fun l0 =>
    let l0t := l0 * tm1
    let lhsG := l0t + 4 * tp1 + a0
    if lhsG < rhsG || (lhsG - rhsG) % 4 != 0 then true
    else
      let g1 := (lhsG - rhsG) / 4
      if g1 >= t then true
      else
        let lhsS := l0t + k2t + a0 + a2
        if lhsS < rhsS || (lhsS - rhsS) % 2 != 0 then true
        else
          let hem := (lhsS - rhsS) / 2
          let elo := if hem + 1 <= t then 0 else (hem + 2 - t) / 2
          let ehi := min (t - 1) (hem / 2)
          if ehi < elo then true
          else
            let baseMod := (a1 * 257 + c1 * c1mod + g1 * g1mod + hem * 16) % tp2
            checkE1 tm1 tp1 tp2 c8 c7 c6 c5 c4 a1 c1 g1 hem a3lo a3hi baseMod elo (ehi - elo + 1)) 9

private def checkQ2 (t tm1 tp1 tp2 t7 tm8 tp28 c8 c7 c6 c5 c4 a1 c1 lo q2 : ℕ) : Bool :=
  let a2 := q2 / tp1
  let c2 := q2 % tp1
  if (4 * tp1 + c2 - 4 * a2) % tp1 > 8 then true
  else
    let rem := (4 * a2 + c2) % tp1
    let k2sOpt :=
      if rem <= 4 then rem + 4
      else if tp1 <= rem + 4 then rem + 4 - tp1
      else 9
    if k2sOpt == 9 then true
    else
      let hi := lo + t7 - 1
      let a0 := lo / tm8
      let a0hi := hi / tm8
      let a3lo := lo / tp28
      let a3hi := hi / tp28
      checkA0A2K t tm1 tp1 tp2 c8 c7 c6 c5 c4 a1 c1 a0 a2 a3lo a3hi k2sOpt &&
      (if a0hi == a0 then true else
        checkA0A2K t tm1 tp1 tp2 c8 c7 c6 c5 c4 a1 c1 (a0 + 1) a2 a3lo a3hi k2sOpt)

private def checkAC (t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 a1 c1 : ℕ) : Bool :=
  let lo := a1 * t8 + c1 * t7
  let q2 := lo / tp7
  checkQ2 t tm1 tp1 tp2 t7 tm8 tp28 c8 c7 c6 c5 c4 a1 c1 lo q2 &&
  checkQ2 t tm1 tp1 tp2 t7 tm8 tp28 c8 c7 c6 c5 c4 a1 c1 lo (q2 + 1)

private def checkL1 (t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 r1 s1 k1s l1 : ℕ) : Bool :=
  let lhsA := (r1 + s1) * t + k1s
  let rhsA := l1 + 4
  let lhsC := r1 * t + k1s + l1
  let rhsC := s1 * t + 4
  if lhsA < rhsA || (lhsA - rhsA) % 8 != 0 || lhsC < rhsC || (lhsC - rhsC) % 2 != 0 then
    true
  else
    let a1 := (lhsA - rhsA) / 8
    let c1 := (lhsC - rhsC) / 2
    if 1 <= a1 && a1 + 7 <= t && c1 < t then
      checkAC t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 a1 c1
    else
      true

private def checkRS (t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 r1 s1 : ℕ) : Bool :=
  allLt (fun k1s =>
    let l1r := ((r1 + s1) * t + k1s + 4) % 8
    checkL1 t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 r1 s1 k1s l1r &&
    (if l1r == 0 then checkL1 t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 c4 r1 s1 k1s 8 else true)) 9

private def checkBase (t : ℕ) : Bool :=
  let tm1 := t - 1
  let tp1 := t + 1
  let tp2 := t + 2
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t2 * t2
  let t5 := t4 * t
  let t6 := t4 * t2
  let t7 := t4 * t3
  let t8 := t4 * t4
  let tm2 := tm1 * tm1
  let tm4 := tm2 * tm2
  let tm8 := tm4 * tm4
  let tp2' := tp1 * tp1
  let tp4 := tp2' * tp2'
  let tp7 := tp4 * tp2' * tp1
  let tp2_2 := tp2 * tp2
  let tp2_4 := tp2_2 * tp2_2
  let tp28 := tp2_4 * tp2_4
  let c8 := t8 + 1
  let c7 := t7 + t
  let c6 := t6 + t2
  let c5 := t5 + t3
  allLt (fun r1 =>
    allLt (fun s1 =>
      if 1 <= r1 + s1 && r1 + s1 <= 7 && s1 <= r1 + 1 && r1 <= s1 + 2 then
        checkRS t tm1 tp1 tp2 t7 t8 tm8 tp7 tp28 c8 c7 c6 c5 t4 r1 s1
      else
        true) 5) 5

private def checkRange (lo len : ℕ) : Bool :=
  allLt (fun dt => checkBase (dt + lo)) len

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_1 : checkRange 11 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_2 : checkRange 37 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_3 : checkRange 63 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_4 : checkRange 89 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_5 : checkRange 115 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_6 : checkRange 141 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_7 : checkRange 167 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_8 : checkRange 193 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_9 : checkRange 219 26 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma checkRange_10 : checkRange 245 25 = true := by decide

private lemma checkBase_of_le269 {t : ℕ} (htlo : 11 ≤ t) (hthi : t ≤ 269) :
    checkBase t = true := by
  have hget : ∀ lo len : ℕ, checkRange lo len = true → lo ≤ t → t < lo + len →
      checkBase t = true := by
    intro lo len hr h1 h2
    have h := allLt_spec hr (k := t - lo) (by omega)
    simpa [Nat.sub_add_cancel h1] using h
  by_cases h1 : t < 37
  · exact hget 11 26 checkRange_1 htlo h1
  by_cases h2 : t < 63
  · exact hget 37 26 checkRange_2 (by omega) h2
  by_cases h3 : t < 89
  · exact hget 63 26 checkRange_3 (by omega) h3
  by_cases h4 : t < 115
  · exact hget 89 26 checkRange_4 (by omega) h4
  by_cases h5 : t < 141
  · exact hget 115 26 checkRange_5 (by omega) h5
  by_cases h6 : t < 167
  · exact hget 141 26 checkRange_6 (by omega) h6
  by_cases h7 : t < 193
  · exact hget 167 26 checkRange_7 (by omega) h7
  by_cases h8 : t < 219
  · exact hget 193 26 checkRange_8 (by omega) h8
  by_cases h9 : t < 245
  · exact hget 219 26 checkRange_9 (by omega) h9
  · exact hget 245 25 checkRange_10 (by omega) (by omega)

private lemma t_pow7_le_pred_pow8 {t : ℕ} (ht : 11 ≤ t) : t ^ 7 ≤ (t - 1) ^ 8 := by
  have hZ : ((t : ℤ) ^ 7) ≤ ((t : ℤ) - 1) ^ 8 := by
    set u : ℤ := (t : ℤ) - 11
    have hu : 0 ≤ u := by omega
    have hexp : ((t : ℤ) - 1) ^ 8 - (t : ℤ) ^ 7 =
        u ^ 8 + 79 * u ^ 7 + 2723 * u ^ 6 + 53459 * u ^ 5 + 653415 * u ^ 4 +
        5087565 * u ^ 3 + 24617929 * u ^ 2 + 67599073 * u + 80512829 := by
      dsimp [u]; ring
    have hpos : 0 ≤ u ^ 8 + 79 * u ^ 7 + 2723 * u ^ 6 + 53459 * u ^ 5 + 653415 * u ^ 4 +
        5087565 * u ^ 3 + 24617929 * u ^ 2 + 67599073 * u + 80512829 := by positivity
    linarith
  have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  rw [← hsub] at hZ
  exact_mod_cast hZ

private lemma nat_mod_eq_of_int_sub {A B M : ℕ} {Q : ℤ}
    (h : (A : ℤ) = (B : ℤ) + Q * (M : ℤ)) : A % M = B % M := by
  have hZ : ((A % M : ℕ) : ℤ) = ((B % M : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod, h, Int.add_mul_emod_self_right]
  exact_mod_cast hZ

private lemma small_base_impossible
    {t a0 a1 c1 e1 g1 m1 a2 c2 a3 : ℕ} {k1 r1 l1 s1 l0 k2 r2 l2 s2 : ℤ}
    (htlo : 11 ≤ t) (hthi : t ≤ 269)
    (ha10 : 0 < a1) (ha1 : a1 + 7 ≤ t) (hc1 : c1 < t) (he1 : e1 < t) (hg1 : g1 < t) (hm1 : m1 < t)
    (ha20 : 0 < a2) (ha2 : a2 < t + 1) (hc2 : c2 < t + 1)
    (hk1lo : -4 ≤ k1) (hk1hi : k1 ≤ 4) (hr1lo : 0 ≤ r1) (hr1hi : r1 ≤ 4)
    (hl1lo : 0 ≤ l1) (hl1hi : l1 ≤ 8) (hs1lo : 0 ≤ s1) (hs1hi : s1 ≤ 4)
    (hl0lo : 0 ≤ l0) (hl0hi : l0 ≤ 8) (hk2lo : -4 ≤ k2) (hk2hi : k2 ≤ 4)
    (hr2lo : 0 ≤ r2) (hl2lo : 0 ≤ l2) (hl2hi : l2 ≤ 8) (_hs2lo : 0 ≤ s2) (hs2hi : s2 ≤ 4)
    (h1u : 4 * (a1 : ℤ) + (c1 : ℤ) = r1 * (t : ℤ) + k1)
    (h1l : 4 * (a1 : ℤ) - (c1 : ℤ) = s1 * (t : ℤ) - l1)
    (h2u : 4 * (a2 : ℤ) + (c2 : ℤ) = r2 * ((t : ℤ) + 1) + k2)
    (h2l : 4 * (a2 : ℤ) - (c2 : ℤ) = s2 * ((t : ℤ) + 1) - l2)
    (hm0_eq : 2 * (a1 : ℤ) + 2 * (c1 : ℤ) + 2 * (e1 : ℤ) + 2 * (g1 : ℤ) + (m1 : ℤ) - (a0 : ℤ) =
      l0 * ((t : ℤ) - 1))
    (hm1_eq : 2 * (a1 : ℤ) - 2 * (c1 : ℤ) + 2 * (e1 : ℤ) - 2 * (g1 : ℤ) + (m1 : ℤ) - (a2 : ℤ) =
      k2 * ((t : ℤ) + 1))
    (ha0_lo : a0 * (t - 1) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (ha0_hi : a1 * t ^ 8 + c1 * t ^ 7 < (a0 + 1) * (t - 1) ^ 8)
    (hq2_lo : (a2 * (t + 1) + c2) * (t + 1) ^ 7 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (hq2_hi : a1 * t ^ 8 + c1 * t ^ 7 < (a2 * (t + 1) + c2 + 1) * (t + 1) ^ 7)
    (ha3_lo : a3 * (t + 2) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7)
    (ha3_hi : a1 * t ^ 8 + c1 * t ^ 7 < (a3 + 1) * (t + 2) ^ 8)
    (ha3_mod : (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
      g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) % (t + 2) = a3)
    (hpal0 : isPal9 (t - 1) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
      g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true)
    (hpal2 : isPal9 (t + 1) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
      g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true)
    (hpal3 : isPal9 (t + 2) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
      g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true) :
    False := by
  obtain ⟨ha8, hc2_eq, hjlo, hjhi, hdlo, hdhi⟩ :=
    middle_base_params (B := (t : ℤ)) (a := (a1 : ℤ)) (c := (c1 : ℤ))
      (by clear * - htlo; omega) (by exact_mod_cast ha10) (by clear * - ha1; omega)
      (by positivity) (by exact_mod_cast hc1)
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi h1u h1l
  obtain ⟨rn, hrn_lt, hrn_eq⟩ : ∃ rn : ℕ, rn < 5 ∧ (rn : ℤ) = r1 :=
    ⟨r1.toNat, by clear * - hr1lo hr1hi; omega, by clear * - hr1lo; omega⟩
  obtain ⟨sn, hsn_lt, hsn_eq⟩ : ∃ sn : ℕ, sn < 5 ∧ (sn : ℤ) = s1 :=
    ⟨s1.toNat, by clear * - hs1lo hs1hi; omega, by clear * - hs1lo; omega⟩
  obtain ⟨k1s, hk1s_lt, hk1s_eq⟩ : ∃ k1s : ℕ, k1s < 9 ∧ (k1s : ℤ) = k1 + 4 :=
    ⟨(k1 + 4).toNat, by clear * - hk1lo hk1hi; omega, by clear * - hk1lo; omega⟩
  obtain ⟨l1n, hl1n_lt, hl1n_eq⟩ : ∃ l1n : ℕ, l1n < 9 ∧ (l1n : ℤ) = l1 :=
    ⟨l1.toNat, by clear * - hl1lo hl1hi; omega, by clear * - hl1lo; omega⟩
  obtain ⟨l0n, hl0n_lt, hl0n_eq⟩ : ∃ l0n : ℕ, l0n < 9 ∧ (l0n : ℤ) = l0 :=
    ⟨l0.toNat, by clear * - hl0lo hl0hi; omega, by clear * - hl0lo; omega⟩
  obtain ⟨k2s, hk2s_lt, hk2s_eq⟩ : ∃ k2s : ℕ, k2s < 9 ∧ (k2s : ℤ) = k2 + 4 :=
    ⟨(k2 + 4).toNat, by clear * - hk2lo hk2hi; omega, by clear * - hk2lo; omega⟩
  have hrs_cond : 1 ≤ rn + sn ∧ rn + sn ≤ 7 ∧ sn ≤ rn + 1 ∧ rn ≤ sn + 2 := by
    clear * - hrn_eq hsn_eq hjlo hjhi hdlo hdhi; omega
  have hA_eq : (rn + sn) * t + k1s = 8 * a1 + (l1n + 4) := by
    zify
    have hrt : ((rn : ℤ) + (sn : ℤ)) * (t : ℤ) = (r1 + s1) * (t : ℤ) := by rw [hrn_eq, hsn_eq]
    linarith only [ha8, hrt, hk1s_eq, hl1n_eq]
  have hC_eq : rn * t + k1s + l1n = 2 * c1 + (sn * t + 4) := by
    zify
    have hrt : (rn : ℤ) * (t : ℤ) = r1 * (t : ℤ) := by rw [hrn_eq]
    have hst : (sn : ℤ) * (t : ℤ) = s1 * (t : ℤ) := by rw [hsn_eq]
    linarith only [hc2_eq, hrt, hst, hk1s_eq, hl1n_eq]
  have hA_ge : ¬ ((rn + sn) * t + k1s < l1n + 4) := by clear * - hA_eq; omega
  have hA_mod : ((rn + sn) * t + k1s - (l1n + 4)) % 8 = 0 := by clear * - hA_eq; omega
  have hC_ge : ¬ (rn * t + k1s + l1n < sn * t + 4) := by clear * - hC_eq; omega
  have hC_mod : (rn * t + k1s + l1n - (sn * t + 4)) % 2 = 0 := by clear * - hC_eq; omega
  have ha_val : ((rn + sn) * t + k1s - (l1n + 4)) / 8 = a1 := by clear * - hA_eq; omega
  have hc_val : (rn * t + k1s + l1n - (sn * t + 4)) / 2 = c1 := by clear * - hC_eq; omega
  have ha1_ge1 : 1 ≤ a1 := by clear * - ha10; omega
  set lo : ℕ := a1 * t ^ 8 + c1 * t ^ 7
  have hlo_eq : a1 * t ^ 8 + (c1 + 1) * t ^ 7 = lo + t ^ 7 := by dsimp [lo]; ring
  have hd0_base : 0 < t - 1 := by clear * - htlo; omega
  have hd0_pos : 0 < (t - 1) ^ 8 := by positivity
  have hd2_pos : 0 < (t + 1) ^ 7 := by positivity
  have hd3_pos : 0 < (t + 2) ^ 8 := by positivity
  have ha0_ge : lo / (t - 1) ^ 8 ≤ a0 := by
    have hlt := (Nat.div_lt_iff_lt_mul hd0_pos).mpr ha0_hi
    clear * - hlt; omega
  have ha0_le_hi : a0 ≤ (lo + t ^ 7 - 1) / (t - 1) ^ 8 := by
    rw [Nat.le_div_iff_mul_le hd0_pos]
    have hlt : a0 * (t - 1) ^ 8 < lo + t ^ 7 := by rwa [← hlo_eq]
    clear * - hlt; omega
  have ha0_le1 : a0 ≤ lo / (t - 1) ^ 8 + 1 := by
    have h1' : a0 * (t - 1) ^ 8 ≤ lo + (t - 1) ^ 8 :=
      le_of_lt (lt_of_lt_of_le (by rwa [← hlo_eq]) (Nat.add_le_add_left (t_pow7_le_pred_pow8 htlo) lo))
    have h2' := (Nat.le_div_iff_mul_le hd0_pos).mpr h1'
    rwa [Nat.add_div_right _ hd0_pos] at h2'
  set q2 : ℕ := a2 * (t + 1) + c2
  have hq2_cases : q2 = lo / (t + 1) ^ 7 ∨ q2 = lo / (t + 1) ^ 7 + 1 := by
    have hge : lo / (t + 1) ^ 7 ≤ q2 := by
      have hlt := (Nat.div_lt_iff_lt_mul hd2_pos).mpr hq2_hi
      clear * - hlt; omega
    have hle : q2 ≤ lo / (t + 1) ^ 7 + 1 := by
      have ht7_le : t ^ 7 ≤ (t + 1) ^ 7 := Nat.pow_le_pow_left (Nat.le_succ t) 7
      have h1' : q2 * (t + 1) ^ 7 ≤ lo + (t + 1) ^ 7 :=
        le_of_lt (lt_of_lt_of_le (by rwa [← hlo_eq]) (Nat.add_le_add_left ht7_le lo))
      have h2' := (Nat.le_div_iff_mul_le hd2_pos).mpr h1'
      rwa [Nat.add_div_right _ hd2_pos] at h2'
    clear * - hge hle; omega
  have ha3_ge : lo / (t + 2) ^ 8 ≤ a3 := by
    have hlt := (Nat.div_lt_iff_lt_mul hd3_pos).mpr ha3_hi
    clear * - hlt; omega
  have ha3_le_hi : a3 ≤ (lo + t ^ 7 - 1) / (t + 2) ^ 8 := by
    rw [Nat.le_div_iff_mul_le hd3_pos]
    have hlt : a3 * (t + 2) ^ 8 < lo + t ^ 7 := by rwa [← hlo_eq]
    clear * - hlt; omega
  have ha3_le1 : (lo + t ^ 7 - 1) / (t + 2) ^ 8 ≤ lo / (t + 2) ^ 8 + 1 := by
    have ht7_le : t ^ 7 ≤ (t + 2) ^ 8 := by
      have h1' : t ^ 7 ≤ (t + 2) ^ 7 := Nat.pow_le_pow_left (by clear * -; omega) 7
      have h2' : (t + 2) ^ 7 ≤ (t + 2) ^ 8 := Nat.pow_le_pow_right (by clear * -; omega) (by decide)
      exact le_trans h1' h2'
    have h1' : lo + t ^ 7 - 1 ≤ lo + (t + 2) ^ 8 := by clear * - ht7_le; omega
    have h2' := Nat.div_le_div_right (c := (t + 2) ^ 8) h1'
    rwa [Nat.add_div_right _ hd3_pos] at h2'
  have ha3_cases : a3 = lo / (t + 2) ^ 8 ∨ a3 = (lo + t ^ 7 - 1) / (t + 2) ^ 8 := by
    clear * - ha3_ge ha3_le_hi ha3_le1; omega
  have hq2_div : q2 / (t + 1) = a2 := by
    dsimp [q2]
    rw [mul_comm a2, Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt hc2, add_zero]
  have hq2_mod : q2 % (t + 1) = c2 := by
    dsimp [q2]
    rw [mul_comm a2, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
  have hl2_ok : ¬ ((4 * (t + 1) + c2 - 4 * a2) % (t + 1) > 8) := by
    obtain ⟨sn2, hsn2_eq⟩ : ∃ sn2 : ℕ, (sn2 : ℤ) = 4 - s2 :=
      ⟨(4 - s2).toNat, by clear * - hs2hi; omega⟩
    obtain ⟨ln2, hln2_eq⟩ : ∃ ln2 : ℕ, (ln2 : ℤ) = l2 :=
      ⟨l2.toNat, by clear * - hl2lo; omega⟩
    have hnat : 4 * (t + 1) + c2 - 4 * a2 = sn2 * (t + 1) + ln2 := by
      have hge4 : 4 * a2 ≤ 4 * (t + 1) + c2 := by clear * - ha2; omega
      zify [hge4]
      have hs2t : (sn2 : ℤ) * ((t : ℤ) + 1) = (4 - s2) * ((t : ℤ) + 1) := by rw [hsn2_eq]
      linarith only [h2l, hs2t, hln2_eq]
    have hrem : (4 * (t + 1) + c2 - 4 * a2) % (t + 1) = ln2 := by
      rw [hnat, mul_comm sn2, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by clear * - htlo hl2hi hln2_eq; omega)]
    clear * - hrem hl2hi hln2_eq; omega
  have hk2s_opt :
      (if (4 * a2 + c2) % (t + 1) ≤ 4 then (4 * a2 + c2) % (t + 1) + 4
       else if t + 1 ≤ (4 * a2 + c2) % (t + 1) + 4 then (4 * a2 + c2) % (t + 1) + 4 - (t + 1)
       else 9) = k2s := by
    by_cases hk2_nonneg : 0 ≤ k2
    · obtain ⟨rn2, hrn2_eq⟩ : ∃ rn2 : ℕ, (rn2 : ℤ) = r2 :=
        ⟨r2.toNat, by clear * - hr2lo; omega⟩
      obtain ⟨kn2, hkn2_eq⟩ : ∃ kn2 : ℕ, (kn2 : ℤ) = k2 :=
        ⟨k2.toNat, by clear * - hk2_nonneg; omega⟩
      have hnat : 4 * a2 + c2 = rn2 * (t + 1) + kn2 := by
        zify
        have hr2t : (rn2 : ℤ) * ((t : ℤ) + 1) = r2 * ((t : ℤ) + 1) := by rw [hrn2_eq]
        linarith only [h2u, hr2t, hkn2_eq]
      have hrem : (4 * a2 + c2) % (t + 1) = kn2 := by
        rw [hnat, mul_comm rn2, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by clear * - htlo hk2hi hkn2_eq; omega)]
      have hrem_le : (4 * a2 + c2) % (t + 1) ≤ 4 := by clear * - hrem hk2hi hkn2_eq; omega
      simp only [hrem_le, ↓reduceIte]
      clear * - hrem hkn2_eq hk2s_eq; omega
    · have hr2_pos : 1 ≤ r2 := by
        by_contra! hle
        have hmul : r2 * ((t : ℤ) + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by clear * - hle; omega) (by clear * - htlo; omega)
        clear * - h2u hmul ha20 hk2_nonneg; omega
      obtain ⟨rn2, hrn2_eq⟩ : ∃ rn2 : ℕ, (rn2 : ℤ) = r2 - 1 :=
        ⟨(r2 - 1).toNat, by clear * - hr2_pos; omega⟩
      obtain ⟨kn2, hkn2_eq⟩ : ∃ kn2 : ℕ, (kn2 : ℤ) = (t : ℤ) + 1 + k2 :=
        ⟨((t : ℤ) + 1 + k2).toNat, by clear * - htlo hk2lo; omega⟩
      have hnat : 4 * a2 + c2 = rn2 * (t + 1) + kn2 := by
        zify
        have hr2t : (rn2 : ℤ) * ((t : ℤ) + 1) = (r2 - 1) * ((t : ℤ) + 1) := by rw [hrn2_eq]
        linarith only [h2u, hr2t, hkn2_eq]
      have hrem : (4 * a2 + c2) % (t + 1) = kn2 := by
        rw [hnat, mul_comm rn2, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by clear * - hk2_nonneg hkn2_eq; omega)]
      have hrem_gt : ¬ ((4 * a2 + c2) % (t + 1) ≤ 4) := by
        clear * - hrem hkn2_eq htlo hk2lo; omega
      have hrem_ge : t + 1 ≤ (4 * a2 + c2) % (t + 1) + 4 := by
        clear * - hrem hkn2_eq hk2lo; omega
      simp only [hrem_gt, hrem_ge, ↓reduceIte]
      clear * - hrem hkn2_eq hk2s_eq; omega
  have hG_eq : l0n * (t - 1) + 4 * (t + 1) + a0 = 4 * g1 + (k2s * (t + 1) + a2 + 4 * c1) := by
    have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by clear * - htlo; omega
    zify
    rw [hsub]
    have hl0t : (l0n : ℤ) * ((t : ℤ) - 1) = l0 * ((t : ℤ) - 1) := by rw [hl0n_eq]
    have hk2t : (k2s : ℤ) * ((t : ℤ) + 1) = (k2 + 4) * ((t : ℤ) + 1) := by rw [hk2s_eq]
    linarith only [hm0_eq, hm1_eq, hl0t, hk2t]
  have hS_eq : l0n * (t - 1) + k2s * (t + 1) + a0 + a2 = 2 * (2 * e1 + m1) + (4 * (t + 1) + 4 * a1) := by
    have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by clear * - htlo; omega
    zify
    rw [hsub]
    have hl0t : (l0n : ℤ) * ((t : ℤ) - 1) = l0 * ((t : ℤ) - 1) := by rw [hl0n_eq]
    have hk2t : (k2s : ℤ) * ((t : ℤ) + 1) = (k2 + 4) * ((t : ℤ) + 1) := by rw [hk2s_eq]
    linarith only [hm0_eq, hm1_eq, hl0t, hk2t]
  have hG_ge : ¬ (l0n * (t - 1) + 4 * (t + 1) + a0 < k2s * (t + 1) + a2 + 4 * c1) := by
    clear * - hG_eq; omega
  have hG_mod : (l0n * (t - 1) + 4 * (t + 1) + a0 - (k2s * (t + 1) + a2 + 4 * c1)) % 4 = 0 := by
    clear * - hG_eq; omega
  have hg_val : (l0n * (t - 1) + 4 * (t + 1) + a0 - (k2s * (t + 1) + a2 + 4 * c1)) / 4 = g1 := by
    clear * - hG_eq; omega
  have hg_lt : ¬ (g1 ≥ t) := by clear * - hg1; omega
  have hS_ge : ¬ (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 < 4 * (t + 1) + 4 * a1) := by
    clear * - hS_eq; omega
  have hS_mod : (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 - (4 * (t + 1) + 4 * a1)) % 2 = 0 := by
    clear * - hS_eq; omega
  have hhem_val : (l0n * (t - 1) + k2s * (t + 1) + a0 + a2 - (4 * (t + 1) + 4 * a1)) / 2 =
      2 * e1 + m1 := by clear * - hS_eq; omega
  set hem : ℕ := 2 * e1 + m1
  set elo : ℕ := if hem + 1 ≤ t then 0 else (hem + 2 - t) / 2
  set ehi : ℕ := min (t - 1) (hem / 2)
  have helo_le : elo ≤ e1 := by
    clear * - hm1
    dsimp [elo, hem]
    split_ifs <;> omega
  have hehi_ge : e1 ≤ ehi := by
    clear * - he1
    dsimp [ehi, hem]
    omega
  have hnot_lt : ¬ (ehi < elo) := by clear * - helo_le hehi_ge; omega
  have hstep_lt : e1 - elo < ehi - elo + 1 := by clear * - helo_le hehi_ge; omega
  have he1_add : elo + (e1 - elo) = e1 := by clear * - helo_le; omega
  have hm1_sub : hem - 2 * e1 = m1 := by clear * -; dsimp [hem]; omega
  have hmod_eq : ((a1 * 257 + c1 * (10 * (t + 2) - 130) + g1 * (4 * (t + 2) - 40) +
      hem * 16) % (t + 2) + 36 * e1) % (t + 2) = a3 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← ha3_mod]
    apply nat_mod_eq_of_int_sub (Q := -(
      (a1 : ℤ) * ((t : ℤ) ^ 7 - 2 * (t : ℤ) ^ 6 + 4 * (t : ℤ) ^ 5 - 8 * (t : ℤ) ^ 4 +
        16 * (t : ℤ) ^ 3 - 32 * (t : ℤ) ^ 2 + 64 * (t : ℤ) - 128) +
      (c1 : ℤ) * ((t : ℤ) ^ 6 - 2 * (t : ℤ) ^ 5 + 4 * (t : ℤ) ^ 4 - 8 * (t : ℤ) ^ 3 +
        16 * (t : ℤ) ^ 2 - 32 * (t : ℤ) + 55) +
      (e1 : ℤ) * ((t : ℤ) ^ 5 - 2 * (t : ℤ) ^ 4 + 2 * (t : ℤ) ^ 3 - 4 * (t : ℤ) ^ 2 +
        9 * (t : ℤ) - 18) +
      (g1 : ℤ) * ((t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 3 + 5 * (t : ℤ) ^ 2 - 10 * (t : ℤ) + 16) +
      (hem : ℤ) * ((t : ℤ) ^ 3 - 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) - 8)))
    have h130 : 130 ≤ 10 * (t + 2) := by clear * - htlo; omega
    have h40 : 40 ≤ 4 * (t + 2) := by clear * - htlo; omega
    have hhemZ : (hem : ℤ) = 2 * (e1 : ℤ) + (m1 : ℤ) := rfl
    push_cast [h130, h40]
    rw [hhemZ]
    ring
  have hcond_false : ((a3 != lo / (t + 2) ^ 8) && (a3 != (lo + t ^ 7 - 1) / (t + 2) ^ 8)) = false := by
    rcases ha3_cases with ha3 | ha3 <;> simp [ha3]
  have hbase : checkBase t = true := checkBase_of_le269 htlo hthi
  have ht2 : t * t = t ^ 2 := by ring
  have ht3 : t ^ 2 * t = t ^ 3 := by ring
  have ht4 : t ^ 2 * t ^ 2 = t ^ 4 := by ring
  have ht5 : t ^ 4 * t = t ^ 5 := by ring
  have ht6 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have ht7 : t ^ 4 * t ^ 3 = t ^ 7 := by ring
  have ht8 : t ^ 4 * t ^ 4 = t ^ 8 := by ring
  have htm8 : ((t - 1) * (t - 1) * ((t - 1) * (t - 1))) *
      ((t - 1) * (t - 1) * ((t - 1) * (t - 1))) = (t - 1) ^ 8 := by ring
  have htp7 : ((t + 1) * (t + 1) * ((t + 1) * (t + 1))) * ((t + 1) * (t + 1)) * (t + 1) =
      (t + 1) ^ 7 := by ring
  have htp28 : ((t + 2) * (t + 2) * ((t + 2) * (t + 2))) *
      ((t + 2) * (t + 2) * ((t + 2) * (t + 2))) = (t + 2) ^ 8 := by ring
  simp only [checkBase, ht2, ht3, ht4, ht5, ht6, ht7, ht8, htm8, htp7, htp28] at hbase
  have h1 := allLt_spec hbase hrn_lt
  have h2 := allLt_spec h1 hsn_lt
  simp only [hrs_cond.1, hrs_cond.2.1, hrs_cond.2.2.1, hrs_cond.2.2.2,
    decide_true, Bool.and_self, ↓reduceIte] at h2
  have h3 := allLt_spec h2 hk1s_lt
  have hl1_match : checkL1 t (t - 1) (t + 1) (t + 2) (t ^ 7) (t ^ 8) ((t - 1) ^ 8)
      ((t + 1) ^ 7) ((t + 2) ^ 8) (t ^ 8 + 1) (t ^ 7 + t) (t ^ 6 + t ^ 2)
      (t ^ 5 + t ^ 3) (t ^ 4) rn sn k1s l1n = true := by
    simp only [Bool.and_eq_true] at h3
    by_cases hl18 : l1n = 8
    · have hr0 : ((rn + sn) * t + k1s + 4) % 8 = 0 := by clear * - hA_eq hl18; omega
      have h3r := h3.2
      simp only [hr0, beq_self_eq_true, ↓reduceIte] at h3r
      simpa [hl18] using h3r
    · have hreq : ((rn + sn) * t + k1s + 4) % 8 = l1n := by clear * - hA_eq hl1n_lt hl18; omega
      simpa [hreq] using h3.1
  simp only [checkL1, hA_ge, hA_mod, hC_ge, hC_mod, ha_val, hc_val, ha1_ge1, ha1, hc1,
    decide_true, decide_false, Bool.false_or, bne_self_eq_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte] at hl1_match
  have hcheckQ2 : checkQ2 t (t - 1) (t + 1) (t + 2) (t ^ 7) ((t - 1) ^ 8) ((t + 2) ^ 8)
      (t ^ 8 + 1) (t ^ 7 + t) (t ^ 6 + t ^ 2) (t ^ 5 + t ^ 3) (t ^ 4) a1 c1 lo q2 = true := by
    simp only [checkAC, Bool.and_eq_true] at hl1_match
    rcases hq2_cases with hq | hq
    · rw [hq]; exact hl1_match.1
    · rw [hq]; exact hl1_match.2
  have hk2s_ne9 : (k2s == 9) = false := by
    simp only [beq_eq_false_iff_ne]
    clear * - hk2s_lt; omega
  have hcheckA0A2K : checkA0A2K t (t - 1) (t + 1) (t + 2)
      (t ^ 8 + 1) (t ^ 7 + t) (t ^ 6 + t ^ 2) (t ^ 5 + t ^ 3) (t ^ 4)
      a1 c1 a0 a2 (lo / (t + 2) ^ 8) ((lo + t ^ 7 - 1) / (t + 2) ^ 8) k2s = true := by
    simp only [checkQ2, hq2_div, hq2_mod, hl2_ok, ↓reduceIte, hk2s_opt, hk2s_ne9,
      Bool.false_eq_true, Bool.and_eq_true] at hcheckQ2
    by_cases ha0_eq : a0 = lo / (t - 1) ^ 8
    · rw [ha0_eq]; exact hcheckQ2.1
    · have ha0_succ : a0 = lo / (t - 1) ^ 8 + 1 := by clear * - ha0_ge ha0_le1 ha0_eq; omega
      have hne : ((lo + t ^ 7 - 1) / (t - 1) ^ 8 == lo / (t - 1) ^ 8) = false := by
        simp only [beq_eq_false_iff_ne]
        clear * - ha0_ge ha0_le_hi ha0_eq; omega
      have hqr := hcheckQ2.2
      rw [hne] at hqr
      simp only [Bool.false_eq_true, ↓reduceIte] at hqr
      rw [ha0_succ]; exact hqr
  have h5 := allLt_spec hcheckA0A2K hl0n_lt
  simp only [hG_ge, hG_mod, hg_val, hg_lt, hS_ge, hS_mod, hhem_val,
    decide_false, Bool.false_or, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte] at h5
  change (if ehi < elo then true else checkE1 (t - 1) (t + 1) (t + 2)
    (t ^ 8 + 1) (t ^ 7 + t) (t ^ 6 + t ^ 2) (t ^ 5 + t ^ 3) (t ^ 4)
    a1 c1 g1 hem (lo / (t + 2) ^ 8) ((lo + t ^ 7 - 1) / (t + 2) ^ 8)
    ((a1 * 257 + c1 * (10 * (t + 2) - 130) + g1 * (4 * (t + 2) - 40) + hem * 16) % (t + 2))
    elo (ehi - elo + 1)) = true at h5
  simp only [hnot_lt, ↓reduceIte, checkE1] at h5
  have h6 := allLt_spec h5 hstep_lt
  simp only [he1_add, hmod_eq, hcond_false, Bool.false_eq_true, ↓reduceIte,
    hm1_sub, hpal0, hpal2, hpal3, Bool.and_self, Bool.not_true] at h6

end OMA.P_oeis_a333512_R1_H1_R1_H3_R1_H1

open OMA.P_oeis_a333512_R1_H1_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H3_R1.H1 := by
  intro n b _hn hb _hlo hhi hall
  obtain ⟨a0, c0, e0, g0, m0, ha00, ha0, hc0, he0, hg0, hm0, h0⟩ := hall 0 (by decide)
  obtain ⟨a1, c1, e1, g1, m1, ha10, ha1, hc1, he1, hg1, hm1, h1⟩ := hall 1 (by decide)
  obtain ⟨a2, c2, e2, g2, m2, ha20, ha2, hc2, he2, hg2, hm2, h2⟩ := hall 2 (by decide)
  obtain ⟨a3, c3, e3, g3, m3, ha30, ha3, hc3, he3, hg3, hm3, h3⟩ := hall 3 (by decide)
  simp only [Nat.add_zero] at ha0 hc0 he0 hg0 hm0 h0
  set t : ℕ := b + 1
  have ht11 : 11 ≤ t := by clear * - hb; omega
  have hb_eq : b = t - 1 := by clear * - hb; omega
  have hb2_eq : b + 2 = t + 1 := by clear * -; omega
  have hb3_eq : b + 3 = t + 2 := by clear * -; omega
  have hbt : (b : ℤ) = (t : ℤ) - 1 := by clear * - hb; omega
  have hsub1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by clear * - ht11; omega
  have hb5Z : (5 : ℤ) ≤ (b : ℤ) := by clear * - hb; omega
  have ht5Z : (5 : ℤ) ≤ (t : ℤ) := by clear * - ht11; omega
  have htp1_5Z : (5 : ℤ) ≤ (t : ℤ) + 1 := by clear * - ht11; omega
  have hb2Z : (2 : ℤ) ≤ (b : ℤ) := by clear * - hb; omega
  have ht2Z : (2 : ℤ) ≤ (t : ℤ) := by clear * - ht11; omega
  have htp1_2Z : (2 : ℤ) ≤ (t : ℤ) + 1 := by clear * - ht11; omega
  have htp2_2Z : (2 : ℤ) ≤ (t : ℤ) + 2 := by clear * - ht11; omega
  have ha2N : a2 < t + 1 := by rw [← hb2_eq]; exact ha2
  have hc2N : c2 < t + 1 := by rw [← hb2_eq]; exact hc2
  have he2N : e2 < t + 1 := by rw [← hb2_eq]; exact he2
  have hg2N : g2 < t + 1 := by rw [← hb2_eq]; exact hg2
  have hm2N : m2 < t + 1 := by rw [← hb2_eq]; exact hm2
  have ha3N : a3 < t + 2 := by rw [← hb3_eq]; exact ha3
  have hc3N : c3 < t + 2 := by rw [← hb3_eq]; exact hc3
  have he3N : e3 < t + 2 := by rw [← hb3_eq]; exact he3
  have hg3N : g3 < t + 2 := by rw [← hb3_eq]; exact hg3
  have hm3N : m3 < t + 2 := by rw [← hb3_eq]; exact hm3
  have ha2Z : (a2 : ℤ) < (t : ℤ) + 1 := by exact_mod_cast ha2N
  have hc2Z : (c2 : ℤ) < (t : ℤ) + 1 := by exact_mod_cast hc2N
  have he2Z : (e2 : ℤ) < (t : ℤ) + 1 := by exact_mod_cast he2N
  have hg2Z : (g2 : ℤ) < (t : ℤ) + 1 := by exact_mod_cast hg2N
  have hm2Z : (m2 : ℤ) < (t : ℤ) + 1 := by exact_mod_cast hm2N
  have ha3Z : (a3 : ℤ) < (t : ℤ) + 2 := by exact_mod_cast ha3N
  have hc3Z : (c3 : ℤ) < (t : ℤ) + 2 := by exact_mod_cast hc3N
  have he3Z : (e3 : ℤ) < (t : ℤ) + 2 := by exact_mod_cast he3N
  have hg3Z : (g3 : ℤ) < (t : ℤ) + 2 := by exact_mod_cast hg3N
  have hm3Z : (m3 : ℤ) < (t : ℤ) + 2 := by exact_mod_cast hm3N
  have ha3Z' : (a3 : ℤ) < ((t : ℤ) + 1) + 1 := by linarith only [ha3Z]
  have hc3Z' : (c3 : ℤ) < ((t : ℤ) + 1) + 1 := by linarith only [hc3Z]
  have he3Z' : (e3 : ℤ) < ((t : ℤ) + 1) + 1 := by linarith only [he3Z]
  have hg3Z' : (g3 : ℤ) < ((t : ℤ) + 1) + 1 := by linarith only [hg3Z]
  have hm3Z' : (m3 : ℤ) < ((t : ℤ) + 1) + 1 := by linarith only [hm3Z]
  have heq01 : (a0 : ℤ) * ((b : ℤ) ^ 8 + 1) + (c0 : ℤ) * ((b : ℤ) ^ 7 + (b : ℤ)) +
      (e0 : ℤ) * ((b : ℤ) ^ 6 + (b : ℤ) ^ 2) + (g0 : ℤ) * ((b : ℤ) ^ 5 + (b : ℤ) ^ 3) +
      (m0 : ℤ) * (b : ℤ) ^ 4 =
      (a1 : ℤ) * (((b : ℤ) + 1) ^ 8 + 1) + (c1 : ℤ) * (((b : ℤ) + 1) ^ 7 + ((b : ℤ) + 1)) +
      (e1 : ℤ) * (((b : ℤ) + 1) ^ 6 + ((b : ℤ) + 1) ^ 2) +
      (g1 : ℤ) * (((b : ℤ) + 1) ^ 5 + ((b : ℤ) + 1) ^ 3) +
      (m1 : ℤ) * ((b : ℤ) + 1) ^ 4 := by
    exact_mod_cast h0.symm.trans h1
  have heq12 : (a1 : ℤ) * ((t : ℤ) ^ 8 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 7 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 6 + (t : ℤ) ^ 2) + (g1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ) ^ 3) +
      (m1 : ℤ) * (t : ℤ) ^ 4 =
      (a2 : ℤ) * (((t : ℤ) + 1) ^ 8 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 7 + ((t : ℤ) + 1)) +
      (e2 : ℤ) * (((t : ℤ) + 1) ^ 6 + ((t : ℤ) + 1) ^ 2) +
      (g2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1) ^ 3) +
      (m2 : ℤ) * ((t : ℤ) + 1) ^ 4 := by
    have hnat : a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4 =
        a2 * ((t + 1) ^ 8 + 1) + c2 * ((t + 1) ^ 7 + (t + 1)) +
        e2 * ((t + 1) ^ 6 + (t + 1) ^ 2) + g2 * ((t + 1) ^ 5 + (t + 1) ^ 3) +
        m2 * (t + 1) ^ 4 := by
      simpa [t, add_assoc] using h1.symm.trans h2
    exact_mod_cast hnat
  have heq23 : (a2 : ℤ) * (((t : ℤ) + 1) ^ 8 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 7 + ((t : ℤ) + 1)) +
      (e2 : ℤ) * (((t : ℤ) + 1) ^ 6 + ((t : ℤ) + 1) ^ 2) +
      (g2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1) ^ 3) +
      (m2 : ℤ) * ((t : ℤ) + 1) ^ 4 =
      (a3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 8 + 1) +
      (c3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 7 + (((t : ℤ) + 1) + 1)) +
      (e3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 6 + (((t : ℤ) + 1) + 1) ^ 2) +
      (g3 : ℤ) * ((((t : ℤ) + 1) + 1) ^ 5 + (((t : ℤ) + 1) + 1) ^ 3) +
      (m3 : ℤ) * (((t : ℤ) + 1) + 1) ^ 4 := by
    have hnat : a2 * ((t + 1) ^ 8 + 1) + c2 * ((t + 1) ^ 7 + (t + 1)) +
        e2 * ((t + 1) ^ 6 + (t + 1) ^ 2) + g2 * ((t + 1) ^ 5 + (t + 1) ^ 3) +
        m2 * (t + 1) ^ 4 =
        a3 * (((t + 1) + 1) ^ 8 + 1) + c3 * (((t + 1) + 1) ^ 7 + ((t + 1) + 1)) +
        e3 * (((t + 1) + 1) ^ 6 + ((t + 1) + 1) ^ 2) +
        g3 * (((t + 1) + 1) ^ 5 + ((t + 1) + 1) ^ 3) +
        m3 * ((t + 1) + 1) ^ 4 := by
      simpa [t, add_assoc] using h2.symm.trans h3
    exact_mod_cast hnat
  obtain ⟨k1, r1, _u1, _w1, hk1lo, hk1hi, hr1lo, hr1hi, _, h1u, _, _⟩ :=
    adjacent_upper (B := (b : ℤ)) hb5Z
      (Nat.cast_pos.mpr ha00) (Nat.cast_lt.mpr ha0) (Nat.cast_nonneg c0) (Nat.cast_lt.mpr hc0)
      (Nat.cast_nonneg e0) (Nat.cast_lt.mpr he0) (Nat.cast_nonneg g0) (Nat.cast_lt.mpr hg0)
      (Nat.cast_nonneg m0) (Nat.cast_lt.mpr hm0)
      (Nat.cast_pos.mpr ha10) (by exact_mod_cast ha1) (Nat.cast_nonneg c1) (by exact_mod_cast hc1) heq01
  have h1u' : 4 * (a1 : ℤ) + (c1 : ℤ) = r1 * (t : ℤ) + k1 := by
    simpa [t] using h1u
  obtain ⟨l0, _s0, _v0, _z0, hl0lo, hl0hi, _, _, hm0_eq, _, _, _⟩ :=
    adjacent_lower (B := (b : ℤ)) hb5Z
      (Nat.cast_pos.mpr ha00) (Nat.cast_lt.mpr ha0) (Nat.cast_nonneg c0) (Nat.cast_lt.mpr hc0)
      (Nat.cast_pos.mpr ha10) (by exact_mod_cast ha1) (Nat.cast_nonneg c1) (by exact_mod_cast hc1)
      (Nat.cast_nonneg e1) (by exact_mod_cast he1) (Nat.cast_nonneg g1) (by exact_mod_cast hg1)
      (Nat.cast_nonneg m1) (by exact_mod_cast hm1) heq01
  have hm0_eq' : 2 * (a1 : ℤ) + 2 * (c1 : ℤ) + 2 * (e1 : ℤ) + 2 * (g1 : ℤ) + (m1 : ℤ) - (a0 : ℤ) =
      l0 * ((t : ℤ) - 1) := by
    rw [← hbt]; exact hm0_eq
  obtain ⟨l1, s1, v1, z1, hl1lo, hl1hi, hs1lo, hs1hi, hm2_eq, h1l, hv1_eq, hz1_eq⟩ :=
    adjacent_lower (B := (t : ℤ)) ht5Z
      (Nat.cast_pos.mpr ha10) (Nat.cast_lt.mpr ha1) (Nat.cast_nonneg c1) (Nat.cast_lt.mpr hc1)
      (Nat.cast_pos.mpr ha20) ha2Z (Nat.cast_nonneg c2) hc2Z
      (Nat.cast_nonneg e2) he2Z (Nat.cast_nonneg g2) hg2Z
      (Nat.cast_nonneg m2) hm2Z heq12
  obtain ⟨k2, r2, u2, w2, hk2lo, hk2hi, hr2lo, hr2hi, hm1_eq, h2u, hu2_eq, hw2_eq⟩ :=
    adjacent_upper (B := (t : ℤ)) ht5Z
      (Nat.cast_pos.mpr ha10) (Nat.cast_lt.mpr ha1) (Nat.cast_nonneg c1) (Nat.cast_lt.mpr hc1)
      (Nat.cast_nonneg e1) (Nat.cast_lt.mpr he1) (Nat.cast_nonneg g1) (Nat.cast_lt.mpr hg1)
      (Nat.cast_nonneg m1) (Nat.cast_lt.mpr hm1)
      (Nat.cast_pos.mpr ha20) ha2Z (Nat.cast_nonneg c2) hc2Z heq12
  obtain ⟨l2, s2, _v2, _z2, hl2lo, hl2hi, hs2lo, hs2hi, _, h2l, _, _⟩ :=
    adjacent_lower (B := (t : ℤ) + 1) htp1_5Z
      (Nat.cast_pos.mpr ha20) ha2Z (Nat.cast_nonneg c2) hc2Z
      (Nat.cast_pos.mpr ha30) ha3Z' (Nat.cast_nonneg c3) hc3Z'
      (Nat.cast_nonneg e3) he3Z' (Nat.cast_nonneg g3) hg3Z'
      (Nat.cast_nonneg m3) hm3Z' heq23
  obtain ⟨k3, _r3, _u3, _w3, hk3lo, hk3hi, _, _, hm3_eq, _, _, _⟩ :=
    adjacent_upper (B := (t : ℤ) + 1) htp1_5Z
      (Nat.cast_pos.mpr ha20) ha2Z (Nat.cast_nonneg c2) hc2Z
      (Nat.cast_nonneg e2) he2Z (Nat.cast_nonneg g2) hg2Z
      (Nat.cast_nonneg m2) hm2Z
      (Nat.cast_pos.mpr ha30) ha3Z' (Nat.cast_nonneg c3) hc3Z' heq23
  have hm3_eq' : 2 * (a2 : ℤ) - 2 * (c2 : ℤ) + 2 * (e2 : ℤ) - 2 * (g2 : ℤ) + (m2 : ℤ) - (a3 : ℤ) =
      k3 * ((t : ℤ) + 2) := by
    simpa [add_assoc] using hm3_eq
  obtain ⟨hlo0, hhi0⟩ := nine_digit_leading_bounds (B := (b : ℤ))
    (a := (a0 : ℤ)) (c := (c0 : ℤ)) (e := (e0 : ℤ)) (g := (g0 : ℤ)) (m := (m0 : ℤ))
    hb2Z (Nat.cast_pos.mpr ha00) (Nat.cast_lt.mpr ha0)
    (Nat.cast_nonneg c0) (Nat.cast_lt.mpr hc0) (Nat.cast_nonneg e0) (Nat.cast_lt.mpr he0)
    (Nat.cast_nonneg g0) (Nat.cast_lt.mpr hg0) (Nat.cast_nonneg m0) (Nat.cast_lt.mpr hm0)
  obtain ⟨hlo1, hhi1⟩ := nine_digit_bounds (B := (t : ℤ))
    (a := (a1 : ℤ)) (c := (c1 : ℤ)) (e := (e1 : ℤ)) (g := (g1 : ℤ)) (m := (m1 : ℤ))
    ht2Z (Nat.cast_pos.mpr ha10) (Nat.cast_lt.mpr ha1)
    (Nat.cast_nonneg c1) (Nat.cast_lt.mpr hc1) (Nat.cast_nonneg e1) (Nat.cast_lt.mpr he1)
    (Nat.cast_nonneg g1) (Nat.cast_lt.mpr hg1) (Nat.cast_nonneg m1) (Nat.cast_lt.mpr hm1)
  obtain ⟨hlo2, hhi2⟩ := nine_digit_bounds (B := (t : ℤ) + 1)
    (a := (a2 : ℤ)) (c := (c2 : ℤ)) (e := (e2 : ℤ)) (g := (g2 : ℤ)) (m := (m2 : ℤ))
    htp1_2Z (Nat.cast_pos.mpr ha20) ha2Z
    (Nat.cast_nonneg c2) hc2Z (Nat.cast_nonneg e2) he2Z
    (Nat.cast_nonneg g2) hg2Z (Nat.cast_nonneg m2) hm2Z
  obtain ⟨hlo3, hhi3⟩ := nine_digit_leading_bounds (B := (t : ℤ) + 2)
    (a := (a3 : ℤ)) (c := (c3 : ℤ)) (e := (e3 : ℤ)) (g := (g3 : ℤ)) (m := (m3 : ℤ))
    htp2_2Z (Nat.cast_pos.mpr ha30) ha3Z
    (Nat.cast_nonneg c3) hc3Z (Nat.cast_nonneg e3) he3Z
    (Nat.cast_nonneg g3) hg3Z (Nat.cast_nonneg m3) hm3Z
  have hhiZ : (a1 : ℤ) * ((t : ℤ) ^ 8 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 7 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 6 + (t : ℤ) ^ 2) + (g1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ) ^ 3) +
      (m1 : ℤ) * (t : ℤ) ^ 4 < ((t : ℤ) - 1) ^ 9 := by
    have hnat : a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4 < b ^ 9 := by
      simpa [t] using h1.symm.trans_lt hhi
    rw [← hbt]
    exact_mod_cast hnat
  have heq01' : (a0 : ℤ) * ((b : ℤ) ^ 8 + 1) + (c0 : ℤ) * ((b : ℤ) ^ 7 + (b : ℤ)) +
      (e0 : ℤ) * ((b : ℤ) ^ 6 + (b : ℤ) ^ 2) + (g0 : ℤ) * ((b : ℤ) ^ 5 + (b : ℤ) ^ 3) +
      (m0 : ℤ) * (b : ℤ) ^ 4 =
      (a1 : ℤ) * ((t : ℤ) ^ 8 + 1) + (c1 : ℤ) * ((t : ℤ) ^ 7 + (t : ℤ)) +
      (e1 : ℤ) * ((t : ℤ) ^ 6 + (t : ℤ) ^ 2) + (g1 : ℤ) * ((t : ℤ) ^ 5 + (t : ℤ) ^ 3) +
      (m1 : ℤ) * (t : ℤ) ^ 4 := by
    simpa [t] using heq01
  have heq23' : (a2 : ℤ) * (((t : ℤ) + 1) ^ 8 + 1) + (c2 : ℤ) * (((t : ℤ) + 1) ^ 7 + ((t : ℤ) + 1)) +
      (e2 : ℤ) * (((t : ℤ) + 1) ^ 6 + ((t : ℤ) + 1) ^ 2) +
      (g2 : ℤ) * (((t : ℤ) + 1) ^ 5 + ((t : ℤ) + 1) ^ 3) +
      (m2 : ℤ) * ((t : ℤ) + 1) ^ 4 =
      (a3 : ℤ) * (((t : ℤ) + 2) ^ 8 + 1) + (c3 : ℤ) * (((t : ℤ) + 2) ^ 7 + ((t : ℤ) + 2)) +
      (e3 : ℤ) * (((t : ℤ) + 2) ^ 6 + ((t : ℤ) + 2) ^ 2) +
      (g3 : ℤ) * (((t : ℤ) + 2) ^ 5 + ((t : ℤ) + 2) ^ 3) +
      (m3 : ℤ) * ((t : ℤ) + 2) ^ 4 := by
    simpa [add_assoc] using heq23
  have ha0_1 : (a1 : ℤ) * (t : ℤ) ^ 8 + (c1 : ℤ) * (t : ℤ) ^ 7 <
      ((a0 : ℤ) + 1) * ((t : ℤ) - 1) ^ 8 := by
    rw [← hbt]
    linarith only [hlo1, heq01', hhi0]
  have ha0_2 : (a0 : ℤ) * ((t : ℤ) - 1) ^ 8 <
      (a1 : ℤ) * (t : ℤ) ^ 8 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 7 := by
    rw [← hbt]
    linarith only [hlo0, heq01', hhi1]
  have hc1t7 : 0 ≤ (c1 : ℤ) * (t : ℤ) ^ 7 :=
    mul_nonneg (Nat.cast_nonneg c1) (pow_nonneg (Nat.cast_nonneg t) 7)
  by_cases hbig : 270 ≤ t
  · have hbigZ : (270 : ℤ) ≤ (t : ℤ) := by exact_mod_cast hbig
    have ha1_le : (a1 : ℤ) ≤ (t : ℤ) - 8 := by
      apply leading_le_sub_eight (by linarith only [hbigZ])
      linarith only [hlo1, hhiZ, hc1t7]
    have ha2_le : (a2 : ℤ) ≤ (t : ℤ) - 8 := by
      apply leading_le_sub_eight (by linarith only [hbigZ])
      have ht8 : (t : ℤ) ^ 8 < ((t : ℤ) + 1) ^ 8 :=
        pow_lt_pow_left₀ (by linarith only [hbigZ]) (Nat.cast_nonneg t) (by decide)
      have hmul : (a2 : ℤ) * (t : ℤ) ^ 8 < (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 :=
        mul_lt_mul_of_pos_left ht8 (Nat.cast_pos.mpr ha20)
      have hc2t7 : 0 ≤ (c2 : ℤ) * ((t : ℤ) + 1) ^ 7 :=
        mul_nonneg (Nat.cast_nonneg c2) (pow_nonneg (by linarith only [hbigZ]) 7)
      linarith only [hmul, hlo2, heq12, hhiZ, hc2t7]
    have hcross1 : (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 7 <
        (a1 : ℤ) * (t : ℤ) ^ 8 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 7 := by
      linarith only [hlo2, heq12, hhi1]
    have hcross2 : (a1 : ℤ) * (t : ℤ) ^ 8 + (c1 : ℤ) * (t : ℤ) ^ 7 <
        (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 7 := by
      linarith only [hlo1, heq12, hhi2]
    have ha3_1 : (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 7 <
        ((a3 : ℤ) + 1) * ((t : ℤ) + 2) ^ 8 := by
      linarith only [hlo2, heq23', hhi3]
    have ha3_2 : (a3 : ℤ) * ((t : ℤ) + 2) ^ 8 <
        (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 7 := by
      linarith only [hlo3, heq23', hhi2]
    exact large_base_impossible hbigZ
      (Nat.cast_pos.mpr ha10) ha1_le (Nat.cast_nonneg c1) (Nat.cast_lt.mpr hc1)
      (Nat.cast_nonneg e1) (Nat.cast_lt.mpr he1) (Nat.cast_nonneg g1) (Nat.cast_lt.mpr hg1)
      (Nat.cast_nonneg m1) (Nat.cast_lt.mpr hm1)
      (Nat.cast_pos.mpr ha20) ha2_le (Nat.cast_nonneg c2) hc2Z
      (Nat.cast_nonneg e2) he2Z (Nat.cast_nonneg g2) hg2Z
      (Nat.cast_nonneg m2) hm2Z
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi
      hk2lo hk2hi hr2lo hr2hi hl2lo hl2hi hs2lo hs2hi
      hl0lo hl0hi hk3lo hk3hi
      h1u' h1l h2u h2l hm1_eq hm2_eq hu2_eq hv1_eq hw2_eq hz1_eq hm0_eq' hm3_eq'
      hcross1 hcross2 ha0_1 ha0_2 ha3_1 ha3_2
  · have hthiN : t ≤ 269 := by clear * - hbig; omega
    have ha1_le7 : (a1 : ℤ) ≤ (t : ℤ) - 7 := by
      apply leading_le_sub_seven (by exact_mod_cast ht11)
      linarith only [hlo1, hhiZ, hc1t7]
    have ha1_le7N : a1 + 7 ≤ t := by clear * - ha1_le7; omega
    have ha0_loN : a0 * (t - 1) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7 := by
      rw [← hsub1] at ha0_2
      exact_mod_cast ha0_2
    have ha0_hiN : a1 * t ^ 8 + c1 * t ^ 7 < (a0 + 1) * (t - 1) ^ 8 := by
      rw [← hsub1] at ha0_1
      exact_mod_cast ha0_1
    have hq2_loN : (a2 * (t + 1) + c2) * (t + 1) ^ 7 < a1 * t ^ 8 + (c1 + 1) * t ^ 7 := by
      have hZ : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ)) * ((t : ℤ) + 1) ^ 7 <
          (a1 : ℤ) * (t : ℤ) ^ 8 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 7 := by
        have hrew : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ)) * ((t : ℤ) + 1) ^ 7 =
            (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + (c2 : ℤ) * ((t : ℤ) + 1) ^ 7 := by ring
        linarith only [hlo2, heq12, hhi1, hrew]
      exact_mod_cast hZ
    have hq2_hiN : a1 * t ^ 8 + c1 * t ^ 7 < (a2 * (t + 1) + c2 + 1) * (t + 1) ^ 7 := by
      have hZ : (a1 : ℤ) * (t : ℤ) ^ 8 + (c1 : ℤ) * (t : ℤ) ^ 7 <
          ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 7 := by
        have hrew : ((a2 : ℤ) * ((t : ℤ) + 1) + (c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 7 =
            (a2 : ℤ) * ((t : ℤ) + 1) ^ 8 + ((c2 : ℤ) + 1) * ((t : ℤ) + 1) ^ 7 := by ring
        linarith only [hlo1, heq12, hhi2, hrew]
      exact_mod_cast hZ
    have ha3_loN : a3 * (t + 2) ^ 8 < a1 * t ^ 8 + (c1 + 1) * t ^ 7 := by
      have hZ : (a3 : ℤ) * ((t : ℤ) + 2) ^ 8 <
          (a1 : ℤ) * (t : ℤ) ^ 8 + ((c1 : ℤ) + 1) * (t : ℤ) ^ 7 := by
        linarith only [hlo3, heq23', heq12, hhi1]
      exact_mod_cast hZ
    have ha3_hiN : a1 * t ^ 8 + c1 * t ^ 7 < (a3 + 1) * (t + 2) ^ 8 := by
      have hZ : (a1 : ℤ) * (t : ℤ) ^ 8 + (c1 : ℤ) * (t : ℤ) ^ 7 <
          ((a3 : ℤ) + 1) * ((t : ℤ) + 2) ^ 8 := by
        linarith only [hlo1, heq12, heq23', hhi3]
      exact_mod_cast hZ
    have ha3_modN : (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) % (t + 2) = a3 := by
      have h13 : a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
          g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4 =
          a3 + (t + 2) * (c3 + (t + 2) * (e3 + (t + 2) * (g3 + (t + 2) *
            (m3 + (t + 2) * (g3 + (t + 2) * (e3 + (t + 2) * (c3 + (t + 2) * a3))))))) := by
        have h13' : a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
            g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4 =
            a3 * ((t + 2) ^ 8 + 1) + c3 * ((t + 2) ^ 7 + (t + 2)) +
            e3 * ((t + 2) ^ 6 + (t + 2) ^ 2) + g3 * ((t + 2) ^ 5 + (t + 2) ^ 3) +
            m3 * (t + 2) ^ 4 := by
          simpa [t, add_assoc] using h1.symm.trans h3
        rw [h13']; ring
      rw [h13, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha3N]
    have hpal0 : isPal9 (t - 1) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true := by
      rw [← hb_eq]
      exact isPal9_of_form ha00 ha0 hc0 he0 hg0 hm0 (h1.symm.trans h0)
    have hpal2 : isPal9 (t + 1) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true := by
      rw [← hb2_eq]
      exact isPal9_of_form ha20 ha2 hc2 he2 hg2 hm2 (h1.symm.trans h2)
    have hpal3 : isPal9 (t + 2) (a1 * (t ^ 8 + 1) + c1 * (t ^ 7 + t) + e1 * (t ^ 6 + t ^ 2) +
        g1 * (t ^ 5 + t ^ 3) + m1 * t ^ 4) = true := by
      rw [← hb3_eq]
      exact isPal9_of_form ha30 ha3 hc3 he3 hg3 hm3 (h1.symm.trans h3)
    exact small_base_impossible ht11 hthiN ha10 ha1_le7N hc1 he1 hg1 hm1
      ha20 ha2N hc2N
      hk1lo hk1hi hr1lo hr1hi hl1lo hl1hi hs1lo hs1hi hl0lo hl0hi hk2lo hk2hi hr2lo
      hl2lo hl2hi hs2lo hs2hi
      h1u' h1l h2u h2l hm0_eq' hm1_eq ha0_loN ha0_hiN hq2_loN hq2_hiN ha3_loN ha3_hiN ha3_modN
      hpal0 hpal2 hpal3
