import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1

-- Step oeis-a376338.R1.H2.R4.H1.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction oeis-a376338.R1.H2.R4.H1.R1.H2.R3.H2.R1
-- Credit: @Stewasev

private lemma z_pow_le_pow {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ ha hab n

private lemma quad_bounds_le6 {k : ℤ} (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    45796 * k - 8 * (220 - 3 * k) ^ 2 ≤ -51656 ∧
    428 * k * (10 * k + 1024) - k * (220 - 3 * k) ^ 2 ≤ 3000000 ∧
    k * (10 * k + 1024) ^ 2 - 8 * (220 - 3 * k) ^ 2 ≤ 10000000 := by
  interval_cases k <;> norm_num

private lemma quad_bounds_ge7 {k : ℤ} (h7 : 7 ≤ k) (h73 : k ≤ 73) :
    3764 ≤ 45796 * k - 8 * (220 - 3 * k) ^ 2 ∧
    -60000000 ≤ 428 * k * (10 * k + 1024) - k * (220 - 3 * k) ^ 2 ∧
    -300000000 ≤ k * (10 * k + 1024) ^ 2 - 8 * (220 - 3 * k) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have h1 : 0 ≤ 428 * k * (10 * k + 1024) := by positivity
    have h2 : k * (220 - 3 * k) ^ 2 ≤ 73 * 220 ^ 2 := by
      have : (220 - 3 * k) ^ 2 ≤ 220 ^ 2 := by nlinarith
      nlinarith
    linarith
  · have h1 : 0 ≤ k * (10 * k + 1024) ^ 2 := by positivity
    have h2 : 8 * (220 - 3 * k) ^ 2 ≤ 8 * 220 ^ 2 := by nlinarith
    linarith

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H2_R1.H2 := by
  intro p x hp hpx h8 hdiv1 hdiv2
  set g : ℤ := x - p
  set d : ℤ := g ^ 2 - 8 * x
  have hx : 1000000000000 < x := by linarith
  have hx0 : 0 ≤ x := by omega
  have hg : 0 < g := by omega
  have hd : 0 < d := by omega
  -- From x ∣ p^4 + 1, deduce x ∣ d^2 + 1
  obtain ⟨l, hl⟩ := hdiv1
  have hdv : x ∣ d ^ 2 + 1 := by
    refine ⟨(x - 2 * p - 8) * (d + p ^ 2) + l, ?_⟩
    linear_combination hl
  obtain ⟨k, hk⟩ := hdv
  have hkx : k * x = d ^ 2 + 1 := by linarith
  have hk_pos : 1 ≤ k := by
    by_contra h
    have : k ≤ 0 := by omega
    have : k * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hx0
    have : 0 < d ^ 2 + 1 := by positivity
    omega
  -- From x - 1 ∣ p^3 * (p - 1) - 2, deduce x - 1 ∣ g^4 - 3*g^3 + 3*g^2 - g - 2
  obtain ⟨t, ht⟩ := hdiv2
  have hq : x - 1 ∣ g ^ 4 - 3 * g ^ 3 + 3 * g ^ 2 - g - 2 := by
    let a : ℤ := 1 - p
    let h0 : ℤ := g ^ 3 + g ^ 2 * a + g * a ^ 2 + a ^ 3 - 3 * (g ^ 2 + g * a + a ^ 2) + 3 * (g + a) - 1
    refine ⟨h0 + t, ?_⟩
    change g ^ 4 - 3 * g ^ 3 + 3 * g ^ 2 - g - 2 = (x - 1) * (h0 + t)
    dsimp only [h0, a, g]
    linear_combination ht
  obtain ⟨h, hh⟩ := hq
  -- Eliminant congruence modulo x - 1
  let u : ℤ := -k - 8 * (d + g ^ 2 - 8)
  have h1 : k - ((g ^ 2 - 8) ^ 2 + 1) = (x - 1) * u := by
    have hd' : d = g ^ 2 - 8 * x := rfl
    dsimp only [u]
    linear_combination hkx + (d + g ^ 2 - 8) * hd'
  let Z : ℤ := 214 * d + (3 * k - 220) * g + 10 * k + 1024
  have hZdiv : x - 1 ∣ Z := by
    refine ⟨(3 * g + 10) * u - 214 * 8 + (3 * g + 19) * h, ?_⟩
    have hd' : d = g ^ 2 - 8 * x := rfl
    dsimp only [Z]
    linear_combination (3 * g + 10) * h1 + 214 * hd' + (3 * g + 19) * hh
  -- Show x^3 < 256 * d^4 first; then x^2 < d^3 follows immediately
  have hmain : x ^ 3 < 256 * d ^ 4 := by
    by_contra hle
    have hle' : 256 * d ^ 4 ≤ x ^ 3 := by omega
    -- Upper bound on d: 4000 * d < x
    have hd_small : 4000 * d < x := by
      by_contra hle2
      have h4 : x ^ 4 ≤ (4000 * d) ^ 4 := z_pow_le_pow hx0 (by omega) 4
      have hx3 : 0 < x ^ 3 := by positivity
      have h5 : 1000000000000 * x ^ 3 < x ^ 4 := by
        have : 1000000000000 * x ^ 3 < x * x ^ 3 := mul_lt_mul_of_pos_right hx hx3
        linarith [show x * x ^ 3 = x ^ 4 by ring]
      have h6 : (4000 * d) ^ 4 = 1000000000000 * (256 * d ^ 4) := by ring
      linarith
    -- Upper bound on k: 4000 * k < x
    have hk_small : 4000 * k < x := by
      have h1' : 4000 * d ^ 2 ≤ x * d := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hd_small) (le_of_lt hd)
        linarith
      have h2' : 4000 * (d ^ 2 + 1) < x * x := by
        have hxd : x * (d + 1) ≤ x * x := mul_le_mul_of_nonneg_left (by omega) hx0
        linarith
      have h3' : (4000 * k) * x < x * x := by linarith [show (4000 * k) * x = 4000 * (k * x) by ring]
      exact lt_of_mul_lt_mul_right h3' hx0
    -- Upper bound on |3*k - 220| * g < (3/4) * x
    have hkg : 4 * |3 * k - 220| * g < 3 * x := by
      have hg2 : g ^ 2 = d + 8 * x := by omega
      have hg2_le : g ^ 2 ≤ 9 * x := by omega
      have hsq : 16 * (3 * k - 220) ^ 2 * g ^ 2 < 9 * x ^ 2 := by
        by_cases hk220 : 3 * k < 220
        · have habs : (3 * k - 220) ^ 2 ≤ 220 ^ 2 := by
            have hlo : -220 ≤ 3 * k - 220 := by omega
            have hhi : 3 * k - 220 ≤ 220 := by omega
            nlinarith
          have hmul : 16 * (3 * k - 220) ^ 2 * g ^ 2 ≤ 16 * 220 ^ 2 * (9 * x) :=
            mul_le_mul (by omega) hg2_le (by positivity) (by positivity)
          have hbig : 16 * 220 ^ 2 * (9 * x) < 9 * x ^ 2 := by
            have : 16 * 220 ^ 2 * 9 < 9 * x := by omega
            have := mul_lt_mul_of_pos_right this (by omega : 0 < x)
            linarith [show 9 * x * x = 9 * x ^ 2 by ring]
          linarith
        · have hge : 220 ≤ 3 * k := by omega
          have h1' : (3 * k - 220) ^ 2 ≤ 9 * k ^ 2 := by
            have : (3 * k - 220) ^ 2 ≤ (3 * k) ^ 2 := z_pow_le_pow (by omega) (by omega) 2
            linarith [show (3 * k) ^ 2 = 9 * k ^ 2 by ring]
          have hd2_big : 1000000000000 ≤ d ^ 2 := by
            have : 1 * x ≤ k * x := mul_le_mul_of_nonneg_right hk_pos hx0
            omega
          have hd4_bound : 100 * (d ^ 2 + 1) ^ 2 ≤ 101 * d ^ 4 := by
            have : 1000000000000 * d ^ 2 ≤ d ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right hd2_big (by positivity)
            linarith [show d ^ 2 * d ^ 2 = d ^ 4 by ring,
                      show 100 * (d ^ 2 + 1) ^ 2 = 100 * d ^ 4 + 200 * d ^ 2 + 100 by ring]
          have hk2x2 : k ^ 2 * x ^ 2 = (d ^ 2 + 1) ^ 2 := by
            linear_combination (k * x + d ^ 2 + 1) * hkx
          have hstep1 : 100 * (k ^ 2 * x ^ 2) * g ^ 2 ≤ (101 * d ^ 4) * (9 * x) := by
            rw [hk2x2]
            exact mul_le_mul hd4_bound hg2_le (by positivity) (by positivity)
          have hstep2 : 256 * ((101 * d ^ 4) * (9 * x)) ≤ 909 * x ^ 4 := by
            have : 909 * (256 * d ^ 4) * x ≤ 909 * x ^ 3 * x :=
              mul_le_mul_of_nonneg_right (by linarith) hx0
            linarith [show 256 * ((101 * d ^ 4) * (9 * x)) = 909 * (256 * d ^ 4) * x by ring,
                      show 909 * x ^ 3 * x = 909 * x ^ 4 by ring]
          have hstep3 : 16 * (9 * k ^ 2) * g ^ 2 * x ^ 2 < 9 * x ^ 4 := by
            have hx4 : 0 < x ^ 4 := by positivity
            linarith [show 16 * (9 * k ^ 2) * g ^ 2 * x ^ 2 = 144 * ((k ^ 2 * x ^ 2) * g ^ 2) by ring]
          have hstep4 : 16 * (3 * k - 220) ^ 2 * g ^ 2 * x ^ 2 ≤ 16 * (9 * k ^ 2) * g ^ 2 * x ^ 2 := by
            have := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 16 * g ^ 2 * x ^ 2 by positivity)
            linarith
          have hstep5 : (16 * (3 * k - 220) ^ 2 * g ^ 2) * x ^ 2 < (9 * x ^ 2) * x ^ 2 := by
            linarith [show (9 * x ^ 2) * x ^ 2 = 9 * x ^ 4 by ring]
          exact lt_of_mul_lt_mul_right hstep5 (by positivity)
      by_contra hge
      have h1' : (3 * x) ^ 2 ≤ (4 * |3 * k - 220| * g) ^ 2 := z_pow_le_pow (by omega) (by omega) 2
      have h2' : (4 * |3 * k - 220| * g) ^ 2 = 16 * (3 * k - 220) ^ 2 * g ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      linarith
    -- Hence |Z| < x - 1, so Z = 0
    have hZ_lt : |Z| < x - 1 := by
      dsimp only [Z]
      have h1' := abs_add_le (214 * d + 10 * k + 1024) ((3 * k - 220) * g)
      rw [abs_of_pos (by omega : 0 < 214 * d + 10 * k + 1024), abs_mul, abs_of_pos hg] at h1'
      have h2' : 214 * d + (3 * k - 220) * g + 10 * k + 1024 =
          (214 * d + 10 * k + 1024) + (3 * k - 220) * g := by ring
      rw [h2']
      linarith
    have hZ0 : Z = 0 := by
      obtain ⟨m, hm⟩ := hZdiv
      have hm0 : m = 0 := by
        by_contra hne
        have h1' : 1 ≤ |m| := Int.one_le_abs hne
        have h2' : x - 1 ≤ |Z| := by
          rw [hm, abs_mul, abs_of_pos (by omega : 0 < x - 1)]
          exact le_mul_of_one_le_right (by omega) h1'
        omega
      rw [hm, hm0, mul_zero]
    -- Z = 0 forces k <= 73
    have hk73 : k ≤ 73 := by
      have hZ_eq : 214 * d + (3 * k - 220) * g + 10 * k + 1024 = 0 := hZ0
      by_contra h
      have : 0 < (3 * k - 220) * g := mul_pos (by omega) hg
      linarith
    -- Eliminate g and x
    have hquad : (45796 * k - 8 * (220 - 3 * k) ^ 2) * d ^ 2 +
        (428 * k * (10 * k + 1024) - k * (220 - 3 * k) ^ 2) * d +
        (k * (10 * k + 1024) ^ 2 - 8 * (220 - 3 * k) ^ 2) = 0 := by
      have hZ_eq : (220 - 3 * k) * g = 214 * d + 10 * k + 1024 := by
        have : 214 * d + (3 * k - 220) * g + 10 * k + 1024 = 0 := hZ0
        linarith
      have hsq : (220 - 3 * k) ^ 2 * g ^ 2 = (214 * d + 10 * k + 1024) ^ 2 := by
        linear_combination ((220 - 3 * k) * g + (214 * d + 10 * k + 1024)) * hZ_eq
      have hg2 : g ^ 2 = d + 8 * x := by omega
      linear_combination -k * hsq + k * (220 - 3 * k) ^ 2 * hg2 + 8 * (220 - 3 * k) ^ 2 * hkx
    have hd_big : 1000000 ≤ d := by
      by_contra h
      have h1' : d ^ 2 ≤ 1000000 ^ 2 := z_pow_le_pow (le_of_lt hd) (by omega) 2
      have h2' : x ≤ k * x := le_mul_of_one_le_left hx0 hk_pos
      omega
    have hd2_ge : 1000000 * d ≤ d ^ 2 := by
      have := mul_le_mul_of_nonneg_right hd_big (le_of_lt hd)
      linarith [show d * d = d ^ 2 by ring]
    by_cases hk6 : k ≤ 6
    · obtain ⟨hA, hB, hC⟩ := quad_bounds_le6 hk_pos hk6
      have t1 : (45796 * k - 8 * (220 - 3 * k) ^ 2) * d ^ 2 ≤ -51656 * d ^ 2 :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      have t2 : (428 * k * (10 * k + 1024) - k * (220 - 3 * k) ^ 2) * d ≤ 3000000 * d :=
        mul_le_mul_of_nonneg_right hB (le_of_lt hd)
      linarith
    · obtain ⟨hA, hB, hC⟩ := quad_bounds_ge7 (by omega) hk73
      have t1 : 3764 * d ^ 2 ≤ (45796 * k - 8 * (220 - 3 * k) ^ 2) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      have t2 : -60000000 * d ≤ (428 * k * (10 * k + 1024) - k * (220 - 3 * k) ^ 2) * d :=
        mul_le_mul_of_nonneg_right hB (le_of_lt hd)
      linarith
  refine ⟨?_, hmain⟩
  -- Deduce x^2 < d^3 from x^3 < 256 * d^4 and x > 10^12
  by_contra hle
  have h1 : (d ^ 3) ^ 4 ≤ (x ^ 2) ^ 4 := z_pow_le_pow (by positivity) (by omega) 4
  have h2 : (x ^ 3) ^ 3 < (256 * d ^ 4) ^ 3 :=
    pow_lt_pow_left₀ hmain (by positivity) (by decide)
  have h3 : 16777216 * x ^ 8 < x ^ 9 := by
    have : 16777216 * x ^ 8 < x * x ^ 8 := mul_lt_mul_of_pos_right (by omega) (by positivity)
    linarith [show x * x ^ 8 = x ^ 9 by ring]
  have h4 : (256 * d ^ 4) ^ 3 = 16777216 * (d ^ 3) ^ 4 := by ring
  have h5 : (x ^ 3) ^ 3 = x ^ 9 := by ring
  have h6 : (x ^ 2) ^ 4 = x ^ 8 := by ring
  linarith
