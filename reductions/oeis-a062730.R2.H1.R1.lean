import OMAReductions.R_oeis_a062730_R2

/-!
# Equal-gap arithmetic progressions in Pascal rows: excluding gaps 4, 5, and 6

For equal index gap d with middle index j = i + d and signed offset u = r - 2j,
clearing the d-step binomial ratios yields a polynomial equation Q_d(r, u^2) = 0
that is strictly increasing in z = u^2 for all r >= 24 and z >= 0.

Because u = r - 2j has the same parity as r, the difference z - r = u^2 - r is
always even. For each d in {4, 5, 6}, Q_d(r, z) changes sign strictly between
two consecutive even offsets above r (or is already strictly positive at the
midpoint lower bound z >= (2d)^2), ruling out all solutions with r >= 24:
- d = 4: cubic Q_4(r, z) satisfies Q_4(r, r+12) < 0 < Q_4(r, r+14) for all r >= 12.
- d = 5: quintic Q_5(r, z) satisfies Q_5(r, r+18) < 0 < Q_5(r, r+20) for r >= 39,
  and Q_5(r, 100) > 0 for 24 <= r <= 38 where u >= 10 gives z >= 100.
- d = 6: quintic Q_6(r, z) satisfies Q_6(r, r+24) < 0 < Q_6(r, r+26) for r >= 293,
  Q_6(r, r+26) < 0 < Q_6(r, r+28) for 118 <= r <= 292, and Q_6(r, 144) > 0 for
  24 <= r <= 117 where u >= 12 gives z >= 144.

This reduces OMA.R_oeis_a062730_R2.H1 from 4 <= d to 7 <= d, split into the
even spacings d = 8, 10, ... (H1) and the odd spacings d = 7, 9, ... (H2).
-/


namespace OMA.R_oeis_a062730_R2_H1_R1

open OMA.S_oeis_a062730

private lemma choose_step (r i : ℕ) (hi : i + 1 ≤ r) :
    (r.choose (i + 1) : ℤ) * ((i : ℤ) + 1) = (r.choose i : ℤ) * ((r : ℤ) - i) := by
  have h := Nat.choose_succ_right_eq r i
  zify [show i ≤ r by omega] at h ⊢
  linear_combination h

private lemma parity_sq_sub (x y : ℤ) : Even ((x - y) ^ 2 - (x + y)) := by
  rcases Int.even_or_odd (x - y) with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨2 * k ^ 2 - k - y, ?_⟩
    have hx : x = y + 2 * k := by omega
    subst hx; ring
  · refine ⟨2 * k ^ 2 + k - y, ?_⟩
    have hx : x = y + 2 * k + 1 := by omega
    subst hx; ring

private lemma ne_add_odd_of_even_sub {n z m : ℤ} (he : Even (z - n)) (hm : Odd m) :
    z ≠ n + m := by
  rintro rfl
  obtain ⟨k, hk⟩ := he
  obtain ⟨t, ht⟩ := hm
  omega

private lemma choose_four_steps (r i : ℕ) (hi : i + 4 ≤ r) :
    (r.choose (i + 4) : ℤ) * (((i : ℤ) + 1) * (i + 2) * (i + 3) * (i + 4)) =
      (r.choose i : ℤ) * (((r : ℤ) - i) * (r - i - 1) * (r - i - 2) * (r - i - 3)) := by
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i + 1) (by omega)
  have e3 := choose_step r (i + 2) (by omega)
  have e4 := choose_step r (i + 3) (by omega)
  push_cast at e1 e2 e3 e4
  linear_combination
    ((i : ℤ) + 1) * ((i : ℤ) + 2) * ((i : ℤ) + 3) * e4 +
    ((i : ℤ) + 1) * ((i : ℤ) + 2) * ((r : ℤ) - i - 3) * e3 +
    ((i : ℤ) + 1) * ((r : ℤ) - i - 2) * ((r : ℤ) - i - 3) * e2 +
    ((r : ℤ) - i - 1) * ((r : ℤ) - i - 2) * ((r : ℤ) - i - 3) * e1

private def Q4 (n z : ℤ) : ℤ :=
  z ^ 3 + (2 * n ^ 2 - n - 56) * z ^ 2 + (n ^ 4 + 6 * n ^ 3 + 148 * n + 784) * z
    - (n ^ 5 + 20 * n ^ 4 + 152 * n ^ 3 + 616 * n ^ 2 + 1632 * n + 2304)

private lemma Q4_ne (n z : ℤ) (hn : 12 ≤ n) (hz : 0 ≤ z) (he : Even (z - n)) :
    Q4 n z ≠ 0 := by
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : Q4 n a ≤ Q4 n b := by
    have hn0 : 0 ≤ n := by omega
    have h2 : 0 ≤ 2 * n ^ 2 - n - 56 := by
      have h (s : ℤ) (hs : 0 ≤ s) : 0 ≤ 2 * (s + 12) ^ 2 - (s + 12) - 56 := by
        ring_nf; positivity
      simpa using h (n - 12) (by omega)
    dsimp [Q4]
    gcongr
  have hlo : Q4 n (n + 12) < 0 := by
    have h (s : ℤ) (hs : 0 ≤ s) : Q4 (s + 12) (s + 12 + 12) < 0 := by
      apply neg_pos.mp; dsimp [Q4]; ring_nf; positivity
    simpa using h (n - 12) (by omega)
  have hhi : 0 < Q4 n (n + 14) := by
    have h (s : ℤ) (hs : 0 ≤ s) : 0 < Q4 (s + 12) (s + 12 + 14) := by
      dsimp [Q4]; ring_nf; positivity
    simpa using h (n - 12) (by omega)
  rcases le_or_gt z (n + 12) with h | h
  · exact (lt_of_le_of_lt (mono z (n + 12) hz h) hlo).ne
  · rcases le_or_gt (n + 14) z with h2 | h2
    · exact (lt_of_lt_of_le hhi (mono (n + 14) z (by omega) h2)).ne'
    · exfalso
      have h13 : z = n + 13 := by omega
      exact ne_add_odd_of_even_sub he ⟨6, by norm_num⟩ h13

/-- No three equally spaced entries at index gap four can be in arithmetic
progression in any row r >= 12. -/
lemma step_four_excluded (r i : ℕ) (hr : 12 ≤ r) (hi : i + 8 ≤ r) :
    2 * r.choose (i + 4) ≠ r.choose i + r.choose (i + 8) := by
  intro hap
  let x : ℤ := i + 4
  let y : ℤ := (r : ℤ) - x
  let rise4 (a : ℤ) := (a + 1) * (a + 2) * (a + 3) * (a + 4)
  let fall4 (a : ℤ) := a * (a - 1) * (a - 2) * (a - 3)
  have hAC := choose_four_steps r i (by omega)
  have hCD := choose_four_steps r (i + 4) (by omega)
  have eAC : (r.choose (i + 4) : ℤ) * fall4 x = (r.choose i : ℤ) * rise4 y := by
    dsimp [x, y, fall4, rise4]; linear_combination hAC
  have eCD : (r.choose (i + 8) : ℤ) * rise4 x = (r.choose (i + 4) : ℤ) * fall4 y := by
    simpa [x, y, rise4, fall4] using hCD
  have he : 2 * (r.choose (i + 4) : ℤ) = r.choose i + r.choose (i + 8) := by exact_mod_cast hap
  have hc : (r.choose (i + 4) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i + 4 ≤ r)).ne'
  have eqn : (r.choose (i + 4) : ℤ) *
      (fall4 x * rise4 x + fall4 y * rise4 y - 2 * rise4 x * rise4 y) = 0 := by
    linear_combination rise4 x * eAC - rise4 y * eCD - rise4 x * rise4 y * he
  have hz := (mul_eq_zero.mp eqn).resolve_left hc
  have hfac : (64 : ℤ) * (x + y + 1) * (x + y + 2) * Q4 (x + y) ((x - y) ^ 2) = 0 := by
    dsimp [rise4, fall4, Q4] at hz ⊢
    linear_combination 256 * hz
  have hpos : (64 : ℤ) * (x + y + 1) * (x + y + 2) ≠ 0 := by
    have hxy : 0 ≤ x + y := by dsimp [x, y]; omega
    positivity
  have hq : Q4 (x + y) ((x - y) ^ 2) = 0 := (mul_eq_zero.mp hfac).resolve_left hpos
  exact Q4_ne (x + y) ((x - y) ^ 2) (by dsimp [x, y]; omega) (sq_nonneg _) (parity_sq_sub x y) hq

private lemma choose_five_steps (r i : ℕ) (hi : i + 5 ≤ r) :
    (r.choose (i + 5) : ℤ) * (((i : ℤ) + 1) * (i + 2) * (i + 3) * (i + 4) * (i + 5)) =
      (r.choose i : ℤ) * (((r : ℤ) - i) * (r - i - 1) * (r - i - 2) * (r - i - 3) * (r - i - 4)) := by
  have e4 := choose_four_steps r i (by omega)
  have e5 := choose_step r (i + 4) (by omega)
  push_cast at e4 e5
  linear_combination
    ((i : ℤ) + 1) * ((i : ℤ) + 2) * ((i : ℤ) + 3) * ((i : ℤ) + 4) * e5 +
    ((r : ℤ) - i - 4) * e4

private def Q5 (n z : ℤ) : ℤ :=
  z ^ 5 + (20 * n ^ 2 + 15 * n - 170) * z ^ 4
    + (110 * n ^ 4 + 540 * n ^ 3 - 560 * n ^ 2 + 600 * n + 10368) * z ^ 3
    + (100 * n ^ 6 + 450 * n ^ 5 - 6900 * n ^ 4 - 42600 * n ^ 3 - 64720 * n ^ 2 - 127440 * n - 270880) * z ^ 2
    + (25 * n ^ 8 + 300 * n ^ 7 + 800 * n ^ 6 + 16200 * n ^ 5 + 238240 * n ^ 4 + 1140960 * n ^ 3
        + 2391360 * n ^ 2 + 3187200 * n + 2771456) * z
    - (25 * n ^ 9 + 850 * n ^ 8 + 12600 * n ^ 7 + 114000 * n ^ 6 + 725520 * n ^ 5 + 3252000 * n ^ 4
        + 9459200 * n ^ 3 + 16448000 * n ^ 2 + 16097280 * n + 7372800)

private lemma Q5_small_pos : ∀ k : Fin 15, 0 < Q5 ((k.val : ℤ) + 24) 100 := by
  decide +kernel

private lemma Q5_ne (n z : ℤ) (hn : 24 ≤ n) (hz : 100 ≤ z) (he : Even (z - n)) :
    Q5 n z ≠ 0 := by
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : Q5 n a ≤ Q5 n b := by
    have hn0 : 0 ≤ n := by omega
    have h4 : 0 ≤ 20 * n ^ 2 + 15 * n - 170 := by
      have h (s : ℤ) (hs : 0 ≤ s) : 0 ≤ 20 * (s + 24) ^ 2 + 15 * (s + 24) - 170 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    have h3 : 0 ≤ 110 * n ^ 4 + 540 * n ^ 3 - 560 * n ^ 2 + 600 * n + 10368 := by
      have h (s : ℤ) (hs : 0 ≤ s) :
          0 ≤ 110 * (s + 24) ^ 4 + 540 * (s + 24) ^ 3 - 560 * (s + 24) ^ 2 + 600 * (s + 24) + 10368 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    have h2 : 0 ≤ 100 * n ^ 6 + 450 * n ^ 5 - 6900 * n ^ 4 - 42600 * n ^ 3
        - 64720 * n ^ 2 - 127440 * n - 270880 := by
      have h (s : ℤ) (hs : 0 ≤ s) :
          0 ≤ 100 * (s + 24) ^ 6 + 450 * (s + 24) ^ 5 - 6900 * (s + 24) ^ 4 - 42600 * (s + 24) ^ 3
            - 64720 * (s + 24) ^ 2 - 127440 * (s + 24) - 270880 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    dsimp [Q5]
    gcongr
  rcases lt_or_ge n 39 with hsmall | hbig
  · let k : Fin 15 := ⟨(n - 24).toNat, by omega⟩
    have hk : (k.val : ℤ) + 24 = n := by dsimp [k]; omega
    have hpos : 0 < Q5 n 100 := by simpa [hk] using Q5_small_pos k
    exact (lt_of_lt_of_le hpos (mono 100 z (by norm_num) hz)).ne'
  · have hlo : Q5 n (n + 18) < 0 := by
      have h (s : ℤ) (hs : 0 ≤ s) : Q5 (s + 24) (s + 24 + 18) < 0 := by
        apply neg_pos.mp; dsimp [Q5]; ring_nf; positivity
      simpa using h (n - 24) (by omega)
    have hhi : 0 < Q5 n (n + 20) := by
      have h (s : ℤ) (hs : 0 ≤ s) : 0 < Q5 (s + 39) (s + 39 + 20) := by
        dsimp [Q5]; ring_nf; positivity
      simpa using h (n - 39) (by omega)
    rcases le_or_gt z (n + 18) with h | h
    · exact (lt_of_le_of_lt (mono z (n + 18) (by omega) h) hlo).ne
    · rcases le_or_gt (n + 20) z with h2 | h2
      · exact (lt_of_lt_of_le hhi (mono (n + 20) z (by omega) h2)).ne'
      · exfalso
        have h19 : z = n + 19 := by omega
        exact ne_add_odd_of_even_sub he ⟨9, by norm_num⟩ h19

/-- No three equally spaced entries at index gap five on the increasing half
can be in arithmetic progression in any row r >= 24. -/
lemma step_five_excluded (r i : ℕ) (hr : 24 ≤ r) (hi : 2 * (i + 10) ≤ r) :
    2 * r.choose (i + 5) ≠ r.choose i + r.choose (i + 10) := by
  intro hap
  let x : ℤ := i + 5
  let y : ℤ := (r : ℤ) - x
  let rise5 (a : ℤ) := (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5)
  let fall5 (a : ℤ) := a * (a - 1) * (a - 2) * (a - 3) * (a - 4)
  have hAC := choose_five_steps r i (by omega)
  have hCD := choose_five_steps r (i + 5) (by omega)
  have eAC : (r.choose (i + 5) : ℤ) * fall5 x = (r.choose i : ℤ) * rise5 y := by
    dsimp [x, y, fall5, rise5]; linear_combination hAC
  have eCD : (r.choose (i + 10) : ℤ) * rise5 x = (r.choose (i + 5) : ℤ) * fall5 y := by
    simpa [x, y, rise5, fall5] using hCD
  have he : 2 * (r.choose (i + 5) : ℤ) = r.choose i + r.choose (i + 10) := by exact_mod_cast hap
  have hc : (r.choose (i + 5) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i + 5 ≤ r)).ne'
  have eqn : (r.choose (i + 5) : ℤ) *
      (fall5 x * rise5 x + fall5 y * rise5 y - 2 * rise5 x * rise5 y) = 0 := by
    linear_combination rise5 x * eAC - rise5 y * eCD - rise5 x * rise5 y * he
  have hz := (mul_eq_zero.mp eqn).resolve_left hc
  have hq : Q5 (x + y) ((x - y) ^ 2) = 0 := by
    have h4 : (4 : ℤ) * Q5 (x + y) ((x - y) ^ 2) = 0 := by
      dsimp [rise5, fall5, Q5] at hz ⊢
      linear_combination 1024 * hz
    omega
  have hu : 10 ≤ y - x := by dsimp [x, y]; omega
  have hsq : 100 ≤ (x - y) ^ 2 := by nlinarith
  exact Q5_ne (x + y) ((x - y) ^ 2) (by dsimp [x, y]; omega) hsq (parity_sq_sub x y) hq

private lemma choose_six_steps (r i : ℕ) (hi : i + 6 ≤ r) :
    (r.choose (i + 6) : ℤ) * (((i : ℤ) + 1) * (i + 2) * (i + 3) * (i + 4) * (i + 5) * (i + 6)) =
      (r.choose i : ℤ) * (((r : ℤ) - i) * (r - i - 1) * (r - i - 2) * (r - i - 3) * (r - i - 4) * (r - i - 5)) := by
  have e5 := choose_five_steps r i (by omega)
  have e6 := choose_step r (i + 5) (by omega)
  push_cast at e5 e6
  linear_combination
    ((i : ℤ) + 1) * ((i : ℤ) + 2) * ((i : ℤ) + 3) * ((i : ℤ) + 4) * ((i : ℤ) + 5) * e6 +
    ((r : ℤ) - i - 5) * e5

private def Q6 (n z : ℤ) : ℤ :=
  9 * z ^ 5 + (60 * n ^ 2 + 15 * n - 1980) * z ^ 4
    + (118 * n ^ 4 + 444 * n ^ 3 - 5488 * n ^ 2 + 5496 * n + 147312) * z ^ 3
    + (60 * n ^ 6 + 210 * n ^ 5 - 9080 * n ^ 4 - 50040 * n ^ 3 + 8960 * n ^ 2 - 719760 * n - 4403520) * z ^ 2
    + (9 * n ^ 8 + 108 * n ^ 7 + 48 * n ^ 6 + 17160 * n ^ 5 + 348208 * n ^ 4 + 2123808 * n ^ 3
        + 6391040 * n ^ 2 + 21037824 * n + 48559104) * z
    - (9 * n ^ 9 + 396 * n ^ 8 + 7944 * n ^ 7 + 102816 * n ^ 6 + 967056 * n ^ 5 + 6427584 * n ^ 4
        + 28075776 * n ^ 3 + 77681664 * n ^ 2 + 137134080 * n + 132710400)

private lemma Q6_small_pos : ∀ k : Fin 94, 0 < Q6 ((k.val : ℤ) + 24) 144 := by
  decide +kernel

private lemma Q6_mid_neg : ∀ k : Fin 175, Q6 ((k.val : ℤ) + 118) ((k.val : ℤ) + 118 + 26) < 0 := by
  decide +kernel

private lemma Q6_mid_pos : ∀ k : Fin 175, 0 < Q6 ((k.val : ℤ) + 118) ((k.val : ℤ) + 118 + 28) := by
  decide +kernel

private lemma Q6_ne (n z : ℤ) (hn : 24 ≤ n) (hz : 144 ≤ z) (he : Even (z - n)) :
    Q6 n z ≠ 0 := by
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : Q6 n a ≤ Q6 n b := by
    have hn0 : 0 ≤ n := by omega
    have h4 : 0 ≤ 60 * n ^ 2 + 15 * n - 1980 := by
      have h (s : ℤ) (hs : 0 ≤ s) : 0 ≤ 60 * (s + 24) ^ 2 + 15 * (s + 24) - 1980 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    have h3 : 0 ≤ 118 * n ^ 4 + 444 * n ^ 3 - 5488 * n ^ 2 + 5496 * n + 147312 := by
      have h (s : ℤ) (hs : 0 ≤ s) :
          0 ≤ 118 * (s + 24) ^ 4 + 444 * (s + 24) ^ 3 - 5488 * (s + 24) ^ 2 + 5496 * (s + 24) + 147312 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    have h2 : 0 ≤ 60 * n ^ 6 + 210 * n ^ 5 - 9080 * n ^ 4 - 50040 * n ^ 3
        + 8960 * n ^ 2 - 719760 * n - 4403520 := by
      have h (s : ℤ) (hs : 0 ≤ s) :
          0 ≤ 60 * (s + 24) ^ 6 + 210 * (s + 24) ^ 5 - 9080 * (s + 24) ^ 4 - 50040 * (s + 24) ^ 3
            + 8960 * (s + 24) ^ 2 - 719760 * (s + 24) - 4403520 := by
        ring_nf; positivity
      simpa using h (n - 24) (by omega)
    dsimp [Q6]
    gcongr
  rcases lt_or_ge n 118 with hsmall | h118
  · let k : Fin 94 := ⟨(n - 24).toNat, by omega⟩
    have hk : (k.val : ℤ) + 24 = n := by dsimp [k]; omega
    have hpos : 0 < Q6 n 144 := by simpa [hk] using Q6_small_pos k
    exact (lt_of_lt_of_le hpos (mono 144 z (by norm_num) hz)).ne'
  · rcases lt_or_ge n 293 with hmid | hbig
    · let k : Fin 175 := ⟨(n - 118).toNat, by omega⟩
      have hk : (k.val : ℤ) + 118 = n := by dsimp [k]; omega
      have hlo : Q6 n (n + 26) < 0 := by simpa [hk] using Q6_mid_neg k
      have hhi : 0 < Q6 n (n + 28) := by simpa [hk] using Q6_mid_pos k
      rcases le_or_gt z (n + 26) with h | h
      · exact (lt_of_le_of_lt (mono z (n + 26) (by omega) h) hlo).ne
      · rcases le_or_gt (n + 28) z with h2 | h2
        · exact (lt_of_lt_of_le hhi (mono (n + 28) z (by omega) h2)).ne'
        · exfalso
          have h27 : z = n + 27 := by omega
          exact ne_add_odd_of_even_sub he ⟨13, by norm_num⟩ h27
    · have hlo : Q6 n (n + 24) < 0 := by
        have h (s : ℤ) (hs : 0 ≤ s) : Q6 (s + 24) (s + 24 + 24) < 0 := by
          apply neg_pos.mp; dsimp [Q6]; ring_nf; positivity
        simpa using h (n - 24) (by omega)
      have hhi : 0 < Q6 n (n + 26) := by
        have h (s : ℤ) (hs : 0 ≤ s) : 0 < Q6 (s + 293) (s + 293 + 26) := by
          dsimp [Q6]; ring_nf; positivity
        simpa using h (n - 293) (by omega)
      rcases le_or_gt z (n + 24) with h | h
      · exact (lt_of_le_of_lt (mono z (n + 24) (by omega) h) hlo).ne
      · rcases le_or_gt (n + 26) z with h2 | h2
        · exact (lt_of_lt_of_le hhi (mono (n + 26) z (by omega) h2)).ne'
        · exfalso
          have h25 : z = n + 25 := by omega
          exact ne_add_odd_of_even_sub he ⟨12, by norm_num⟩ h25

/-- No three equally spaced entries at index gap six on the increasing half
can be in arithmetic progression in any row r >= 24. -/
lemma step_six_excluded (r i : ℕ) (_hr : 24 ≤ r) (hi : 2 * (i + 12) ≤ r) :
    2 * r.choose (i + 6) ≠ r.choose i + r.choose (i + 12) := by
  intro hap
  let x : ℤ := i + 6
  let y : ℤ := (r : ℤ) - x
  let rise6 (a : ℤ) := (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6)
  let fall6 (a : ℤ) := a * (a - 1) * (a - 2) * (a - 3) * (a - 4) * (a - 5)
  have hAC := choose_six_steps r i (by omega)
  have hCD := choose_six_steps r (i + 6) (by omega)
  have eAC : (r.choose (i + 6) : ℤ) * fall6 x = (r.choose i : ℤ) * rise6 y := by
    dsimp [x, y, fall6, rise6]; linear_combination hAC
  have eCD : (r.choose (i + 12) : ℤ) * rise6 x = (r.choose (i + 6) : ℤ) * fall6 y := by
    simpa [x, y, rise6, fall6] using hCD
  have he : 2 * (r.choose (i + 6) : ℤ) = r.choose i + r.choose (i + 12) := by exact_mod_cast hap
  have hc : (r.choose (i + 6) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i + 6 ≤ r)).ne'
  have eqn : (r.choose (i + 6) : ℤ) *
      (fall6 x * rise6 x + fall6 y * rise6 y - 2 * rise6 x * rise6 y) = 0 := by
    linear_combination rise6 x * eAC - rise6 y * eCD - rise6 x * rise6 y * he
  have hz := (mul_eq_zero.mp eqn).resolve_left hc
  have hfac : (16 : ℤ) * (x + y + 1) * (x + y + 2) * Q6 (x + y) ((x - y) ^ 2) = 0 := by
    dsimp [rise6, fall6, Q6] at hz ⊢
    linear_combination 4096 * hz
  have hpos : (16 : ℤ) * (x + y + 1) * (x + y + 2) ≠ 0 := by
    have hxy : 0 ≤ x + y := by dsimp [x, y]; omega
    positivity
  have hq : Q6 (x + y) ((x - y) ^ 2) = 0 := (mul_eq_zero.mp hfac).resolve_left hpos
  have hu : 12 ≤ y - x := by dsimp [x, y]; omega
  have hsq : 144 ≤ (x - y) ^ 2 := by nlinarith
  exact Q6_ne (x + y) ((x - y) ^ 2) (by dsimp [x, y]; omega) hsq (parity_sq_sub x y) hq

/-- Equal-gap progressions with even spacing at least eight (d = 8, 10, ...). -/
def H1 : Prop :=
  ∀ r i d : ℕ, 24 ≤ r → 7 ≤ d → Even d → 2*(i+2*d) ≤ r →
    d*(r-(i+d)-(i+2*d)) < i+2*d →
    2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

/-- Equal-gap progressions with odd spacing at least seven (d = 7, 9, ...). -/
def H2 : Prop :=
  ∀ r i d : ℕ, 24 ≤ r → 7 ≤ d → Odd d → 2*(i+2*d) ≤ r →
    d*(r-(i+d)-(i+2*d)) < i+2*d →
    2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2.H1 := by
  intro heven hodd r i d hr hd hhalf hgap hap
  by_cases h4 : d = 4
  · subst h4
    exact (step_four_excluded r i (by omega) (by omega) hap).elim
  · by_cases h5 : d = 5
    · subst h5
      exact (step_five_excluded r i hr hhalf hap).elim
    · by_cases h6 : d = 6
      · subst h6
        exact (step_six_excluded r i hr hhalf hap).elim
      · rcases Nat.even_or_odd d with he | ho
        · exact heven r i d hr (by omega) he hhalf hgap hap
        · exact hodd r i d hr (by omega) ho hhalf hgap hap

end OMA.R_oeis_a062730_R2_H1_R1
