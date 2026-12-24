import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1

-- Step mse-4815847.R1.H2.R2.H1.R1.H3.R1.H2
-- Credit: @mettavector

namespace Mse4815847H3R1H2Proof

open Finset OMA.S_mse_4815847


private def fq0 (B D : ℤ) : ℤ := 45216 + 2018 * D - 20 * D^2 - 97048 * B - 62 * B * D + 10 * B * D^2 - 29022 * B^2 - 134 * B^2 * D - 1996 * B^3 + 58 * B^3 * D
private def fq1 (B D : ℤ) : ℤ := -52096 - 145 * D + 2 * D^2 - 13998 * B - 62 * B * D - 936 * B^2 + 26 * B^2 * D
private def ff0 (B D : ℤ) : ℤ := 14615040 + 10643648 * D + 75760 * D^2 - 620 * D^3 - D^4 - 30963840 * B - 3825408 * B * D + 4780 * B * D^2 + 415 * B * D^3 + 87389600 * B^2 - 376980 * B^2 * D - 17925 * B^2 * D^2 - 65 * B^2 * D^3 - 11427800 * B^3 - 4510 * B^3 * D + 6720 * B^3 * D^2 - 5738900 * B^4 - 80855 * B^4 * D - 735 * B^4 * D^2 - 285740 * B^5 + 23937 * B^5 * D - 10860 * B^6 - 2207 * B^6 * D
private def ff1 (B D : ℤ) : ℤ := -18439040 - 1342368 * D + 40 * D^2 + 46 * D^3 + 37836800 * B + 77960 * B * D - 4470 * B * D^2 - 11 * B * D^3 - 5279800 * B^2 + 10490 * B^2 * D + 1935 * B^2 * D^2 - 2577500 * B^3 - 35675 * B^3 * D - 230 * B^3 * D^2 - 128100 * B^4 + 10705 * B^4 * D - 4860 * B^5 - 987 * B^5 * D
private def gg0 (B D : ℤ) : ℤ := -346982608896 - 76050006272 * D + 3431764544 * D^2 + 84009296 * D^3 + 248316 * D^4 - 4048 * D^5 - 4 * D^6 - 1243744859136 * B - 48771824192 * B * D - 4171782016 * B * D^2 - 77055812 * B * D^3 + 344630 * B * D^4 + 3676 * B * D^5 - 1810958978816 * B^2 + 154562183776 * B^2 * D + 3798224576 * B^2 * D^2 + 8283974 * B^2 * D^3 - 484372 * B^2 * D^4 - 748 * B^2 * D^5 - 825741466176 * B^3 - 33228636320 * B^3 * D - 1701389772 * B^3 * D^2 + 12065282 * B^3 * D^3 + 194648 * B^3 * D^4 + 736231359264 * B^4 + 33956247280 * B^4 * D - 66114990 * B^4 * D^2 - 10165620 * B^4 * D^3 - 24712 * B^4 * D^4 - 24421442464 * B^5 - 11419665260 * B^5 * D + 115340326 * B^5 * D^2 + 2996192 * B^5 * D^3 + 86685271936 * B^6 - 1653879158 * B^6 * D - 72392604 * B^6 * D^2 - 301112 * B^6 * D^3 - 24378330084 * B^7 + 364427494 * B^7 * D + 17803304 * B^7 * D^2 - 5854186174 * B^8 - 169123740 * B^8 * D - 1546868 * B^8 * D^2 + 223489036 * B^9 + 36198980 * B^9 * D - 13992240 * B^10 - 2842588 * B^10 * D
private def gg1 (B D : ℤ) : ℤ := -335369901056 - 1250729152 * D - 552543856 * D^2 - 7715396 * D^3 + 24543 * D^4 + 216 * D^5 - 685594888192 * B + 33624103840 * B * D + 756835856 * B * D^2 + 2109186 * B * D^3 - 61272 * B * D^4 - 76 * B * D^5 - 334240909248 * B^2 - 13932882576 * B^2 * D - 413962676 * B^2 * D^2 + 2432317 * B^2 * D^3 + 32012 * B^2 * D^4 + 334445429536 * B^3 + 11306076224 * B^3 * D + 5120438 * B^3 * D^2 - 2427580 * B^3 * D^3 - 4784 * B^3 * D^4 - 10524093600 * B^4 - 4016738316 * B^4 * D + 36783233 * B^4 * D^2 + 786580 * B^4 * D^3 + 38782740336 * B^5 - 477828338 * B^5 * D - 24905376 * B^5 * D^2 - 84552 * B^5 * D^3 - 10901990428 * B^6 + 152982195 * B^6 * D + 6343012 * B^6 * D^2 - 2618068422 * B^7 - 75008684 * B^7 * D - 564656 * B^7 * D^2 + 99947344 * B^8 + 16188676 * B^8 * D - 6257520 * B^9 - 1271244 * B^9 * D

private lemma peq_Q1 (m t A B D : ℤ) (hB : B = 5 * m + 1) (hA : A = 10 * t - 15 * m - 15) (hD : D = A^2 - 5 * B^2) :
    let j := t - 1
    let u := m - 2 * j + 1
    let q1n := (m - j + 1) * u * (u + 2) - j * (m + 1)
    1000 * (q1n * t * (t + 1) * 100 - (m - t) * (m - t + 1) * u^2 * (u + 2) * 100 - (u + 2) * (m - t + 1) * (t + 1)) = 2 * (fq0 B D + A * fq1 B D) := by
  subst hD; subst hA; subst hB; unfold fq0 fq1; ring

private lemma cert_Q1_pos_BD (B y : ℤ) (hB : 1500 ≤ B) (hy : 0 ≤ y) (hK : 6 * y ≤ B^2) :
    fq0 B (-y) < 0 ∧ fq1 B (-y) < 0 ∧ (fq0 B (-y))^2 < (5 * B^2 - y) * (fq1 B (-y))^2 := by
  have hBp : 0 < B := by omega
  have hB2 : 2250000 ≤ B^2 := by nlinarith
  have hB3 : 3375000000 ≤ B^3 := by nlinarith
  have h1 : fq0 B (-y) < 0 := by
    have heq : -fq0 B (-y) = 1996 * B^3 + 58 * y * B^3 + 29022 * B^2 - 134 * y * B^2 + 97048 * B - 62 * y * B - 10 * y^2 * B - 45216 + 2018 * y + 20 * y^2 := by unfold fq0; ring
    have hyB : 0 ≤ y * B := mul_nonneg hy hBp.le
    have hyB2 : 0 ≤ y * B^2 := mul_nonneg hy (sq_nonneg B)
    have c1 : 10 * y^2 * B ≤ 2 * y * B^3 := by nlinarith [mul_le_mul_of_nonneg_right hK hyB]
    have c2 : 134 * y * B^2 ≤ y * B^3 := by nlinarith [mul_le_mul_of_nonneg_left hB hyB2]
    have c3 : 62 * y * B ≤ y * B^3 := by nlinarith [mul_le_mul_of_nonneg_left hB2 hyB]
    have c4 : 45216 < 1996 * B^3 := by linarith
    have c5 : 0 ≤ 29022 * B^2 + 97048 * B + 2018 * y + 20 * y^2 := by positivity
    have c6 : 0 ≤ 54 * y * B^3 := by positivity
    linarith
  have h2 : fq1 B (-y) < 0 := by
    have heq : -fq1 B (-y) = 936 * B^2 + 26 * y * B^2 + 13998 * B - 62 * y * B + 52096 - 145 * y - 2 * y^2 := by unfold fq1; ring
    have hyB : 0 ≤ y * B := mul_nonneg hy hBp.le
    have c1 : 62 * y * B ≤ y * B^2 := by nlinarith [mul_le_mul_of_nonneg_left hB hyB]
    have c2 : 145 * y ≤ y * B^2 := by nlinarith [mul_le_mul_of_nonneg_left hB2 hy]
    have c3 : 2 * y^2 ≤ y * B^2 := by nlinarith [mul_le_mul_of_nonneg_right hK hy]
    have c4 : 0 ≤ 23 * y * B^2 := by positivity
    have c5 : 0 < 936 * B^2 + 13998 * B + 52096 := by positivity
    linarith
  have h3 : (fq0 B (-y))^2 < (5 * B^2 - y) * (fq1 B (-y))^2 := by
    have heq : (5 * B^2 - y) * (fq1 B (-y))^2 - (fq0 B (-y))^2 = -2044486656 - 2531501440 * y + 12844156 * y^2 + 106639 * y^3 - 980 * y^4 - 4 * y^5 + 8776244736 * B - 1855772128 * B * y + 5983316 * B * y^2 + 80852 * B * y^3 + 152 * B * y^4 + 6776169280 * B^2 - 486223644 * B^2 * y - 321535 * B^2 * y^2 + 14460 * B^2 * y^3 + 24 * B^2 * y^4 + 1839846240 * B^3 - 52004084 * B^3 * y - 551996 * B^3 * y^2 - 536 * B^3 * y^3 + 237646480 * B^4 - 599264 * B^4 * y - 56716 * B^4 * y^2 - 36 * B^4 * y^3 + 15165456 * B^5 + 227536 * B^5 * y - 576 * B^5 * y^2 + 396464 * B^6 + 11824 * B^6 * y + 16 * B^6 * y^2 := by unfold fq0 fq1; ring
    have hBp_le : ∀ k : ℕ, (1500 : ℤ)^k ≤ B^k := fun k => pow_le_pow_left₀ (by norm_num) hB k
    have hy_le : ∀ k : ℕ, (6 : ℤ)^k * y^k ≤ B^(2*k) := fun k => by
      calc (6 : ℤ)^k * y^k = (6 * y)^k := by rw [mul_pow]
        _ ≤ (B^2)^k := pow_le_pow_left₀ (by linarith) hK k
        _ = B^(2*k) := by rw [← pow_mul]
    have hn0 : (2044486656 : ℤ) ≤ B^6 := by have hb := hBp_le 6; norm_num at hb; linarith
    have hn1 : 2531501440 * y ≤ 1 * B^6 * y := by
      have hb := hBp_le 6
      have h1 : (11390625000000000000 : ℤ) * B^0 * y ≤ B^6 * y := by
        calc (11390625000000000000 : ℤ) * B^0 * y = ((1500 : ℤ)^6) * (B^0 * y) := by ring
          _ ≤ B^6 * (B^0 * y) := by gcongr
          _ = B^6 * y := by ring
      have hpos : (0 : ℤ) ≤ B^0 * y := by positivity
      linarith only [h1, hpos]
    have hn2 : 980 * y^4 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 2
      have hy' := hy_le 2
      have h1 : (81000000 : ℤ) * B^0 * y^4 ≤ B^6 * y^2 := by
        calc (81000000 : ℤ) * B^0 * y^4 = ((1500 : ℤ)^2) * ((6 : ℤ)^2 * y^2) * (B^0 * y^2) := by ring
          _ ≤ B^2 * B^(2 * 2) * (B^0 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^0 * y^4 := by positivity
      linarith only [h1, hpos]
    have hn3 : 4 * y^5 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 0
      have hy' := hy_le 3
      have h1 : (216 : ℤ) * B^0 * y^5 ≤ B^6 * y^2 := by
        calc (216 : ℤ) * B^0 * y^5 = ((1500 : ℤ)^0) * ((6 : ℤ)^3 * y^3) * (B^0 * y^2) := by ring
          _ ≤ B^0 * B^(2 * 3) * (B^0 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^0 * y^5 := by positivity
      linarith only [h1, hpos]
    have hn4 : 1855772128 * B * y ≤ 1 * B^6 * y := by
      have hb := hBp_le 5
      have h1 : (7593750000000000 : ℤ) * B^1 * y ≤ B^6 * y := by
        calc (7593750000000000 : ℤ) * B^1 * y = ((1500 : ℤ)^5) * (B^1 * y) := by ring
          _ ≤ B^5 * (B^1 * y) := by gcongr
          _ = B^6 * y := by ring
      have hpos : (0 : ℤ) ≤ B^1 * y := by positivity
      linarith only [h1, hpos]
    have hn5 : 486223644 * B^2 * y ≤ 1 * B^6 * y := by
      have hb := hBp_le 4
      have h1 : (5062500000000 : ℤ) * B^2 * y ≤ B^6 * y := by
        calc (5062500000000 : ℤ) * B^2 * y = ((1500 : ℤ)^4) * (B^2 * y) := by ring
          _ ≤ B^4 * (B^2 * y) := by gcongr
          _ = B^6 * y := by ring
      have hpos : (0 : ℤ) ≤ B^2 * y := by positivity
      linarith only [h1, hpos]
    have hn6 : 321535 * B^2 * y^2 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 4
      have hy' := hy_le 0
      have h1 : (5062500000000 : ℤ) * B^2 * y^2 ≤ B^6 * y^2 := by
        calc (5062500000000 : ℤ) * B^2 * y^2 = ((1500 : ℤ)^4) * ((6 : ℤ)^0 * y^0) * (B^2 * y^2) := by ring
          _ ≤ B^4 * B^(2 * 0) * (B^2 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^2 * y^2 := by positivity
      linarith only [h1, hpos]
    have hn7 : 52004084 * B^3 * y ≤ 1 * B^6 * y := by
      have hb := hBp_le 3
      have h1 : (3375000000 : ℤ) * B^3 * y ≤ B^6 * y := by
        calc (3375000000 : ℤ) * B^3 * y = ((1500 : ℤ)^3) * (B^3 * y) := by ring
          _ ≤ B^3 * (B^3 * y) := by gcongr
          _ = B^6 * y := by ring
      have hpos : (0 : ℤ) ≤ B^3 * y := by positivity
      linarith only [h1, hpos]
    have hn8 : 551996 * B^3 * y^2 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 3
      have hy' := hy_le 0
      have h1 : (3375000000 : ℤ) * B^3 * y^2 ≤ B^6 * y^2 := by
        calc (3375000000 : ℤ) * B^3 * y^2 = ((1500 : ℤ)^3) * ((6 : ℤ)^0 * y^0) * (B^3 * y^2) := by ring
          _ ≤ B^3 * B^(2 * 0) * (B^3 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^3 * y^2 := by positivity
      linarith only [h1, hpos]
    have hn9 : 536 * B^3 * y^3 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 1
      have hy' := hy_le 1
      have h1 : (9000 : ℤ) * B^3 * y^3 ≤ B^6 * y^2 := by
        calc (9000 : ℤ) * B^3 * y^3 = ((1500 : ℤ)^1) * ((6 : ℤ)^1 * y^1) * (B^3 * y^2) := by ring
          _ ≤ B^1 * B^(2 * 1) * (B^3 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^3 * y^3 := by positivity
      linarith only [h1, hpos]
    have hn10 : 599264 * B^4 * y ≤ 1 * B^6 * y := by
      have hb := hBp_le 2
      have h1 : (2250000 : ℤ) * B^4 * y ≤ B^6 * y := by
        calc (2250000 : ℤ) * B^4 * y = ((1500 : ℤ)^2) * (B^4 * y) := by ring
          _ ≤ B^2 * (B^4 * y) := by gcongr
          _ = B^6 * y := by ring
      have hpos : (0 : ℤ) ≤ B^4 * y := by positivity
      linarith only [h1, hpos]
    have hn11 : 56716 * B^4 * y^2 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 2
      have hy' := hy_le 0
      have h1 : (2250000 : ℤ) * B^4 * y^2 ≤ B^6 * y^2 := by
        calc (2250000 : ℤ) * B^4 * y^2 = ((1500 : ℤ)^2) * ((6 : ℤ)^0 * y^0) * (B^4 * y^2) := by ring
          _ ≤ B^2 * B^(2 * 0) * (B^4 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^4 * y^2 := by positivity
      linarith only [h1, hpos]
    have hn12 : 36 * B^4 * y^3 ≤ 6 * B^6 * y^2 := by
      have hb := hBp_le 0
      have hy' := hy_le 1
      have h1 : (6 : ℤ) * B^4 * y^3 ≤ B^6 * y^2 := by
        calc (6 : ℤ) * B^4 * y^3 = ((1500 : ℤ)^0) * ((6 : ℤ)^1 * y^1) * (B^4 * y^2) := by ring
          _ ≤ B^0 * B^(2 * 1) * (B^4 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^4 * y^3 := by positivity
      linarith only [h1, hpos]
    have hn13 : 576 * B^5 * y^2 ≤ 1 * B^6 * y^2 := by
      have hb := hBp_le 1
      have hy' := hy_le 0
      have h1 : (1500 : ℤ) * B^5 * y^2 ≤ B^6 * y^2 := by
        calc (1500 : ℤ) * B^5 * y^2 = ((1500 : ℤ)^1) * ((6 : ℤ)^0 * y^0) * (B^5 * y^2) := by ring
          _ ≤ B^1 * B^(2 * 0) * (B^5 * y^2) := by gcongr
          _ = B^6 * y^2 := by ring
      have hpos : (0 : ℤ) ≤ B^5 * y^2 := by positivity
      linarith only [h1, hpos]
    have hpos_rest : 0 ≤ 12844156 * y^2 + 106639 * y^3 + 8776244736 * B + 5983316 * B * y^2 + 80852 * B * y^3 + 152 * B * y^4 + 6776169280 * B^2 + 14460 * B^2 * y^3 + 24 * B^2 * y^4 + 1839846240 * B^3 + 237646480 * B^4 + 15165456 * B^5 + 227536 * B^5 * y := by positivity
    have htop : 0 < (396463 : ℤ) * B^6 + (11819 : ℤ) * B^6 * y + (3 : ℤ) * B^6 * y^2 := by positivity
    linarith only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hpos_rest, htop, heq]
  exact ⟨h1, h2, h3⟩

private lemma cert_Q1_neg_D (m t : ℤ) (hm : 300 ≤ m)
    (hAneg : 10 * t - 15 * m - 15 < 0)
    (hD : (10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2 ≤ 0)
    (hK : 6 * (5 * (5 * m + 1)^2 - (10 * t - 15 * m - 15)^2) ≤ (5 * m + 1)^2) :
    let j := t - 1
    let u := m - 2 * j + 1
    let q1n := (m - j + 1) * u * (u + 2) - j * (m + 1)
    0 < q1n * t * (t + 1) * 100 - (m - t) * (m - t + 1) * u^2 * (u + 2) * 100 - (u + 2) * (m - t + 1) * (t + 1) := by
  intro j u q1n
  set B : ℤ := 5 * m + 1
  set A : ℤ := 10 * t - 15 * m - 15
  set D : ℤ := A^2 - 5 * B^2
  have hPeq := peq_Q1 m t A B D rfl rfl rfl
  have ⟨h1, h2, h3⟩ := cert_Q1_pos_BD B (-D) (by omega) (by dsimp [D]; linarith) (by dsimp [D]; linarith)
  have hneg_neg : -(-D) = D := neg_neg D
  rw [hneg_neg] at h1 h2 h3
  have hA2 : 5 * B^2 - (-D) = A^2 := by dsimp [D]; ring
  rw [hA2] at h3
  have hfac : (A * fq1 B D - fq0 B D) * (fq0 B D + A * fq1 B D) = A^2 * (fq1 B D)^2 - (fq0 B D)^2 := by ring
  have hdiff : 0 < A * fq1 B D - fq0 B D := by nlinarith
  have hpos : 0 < fq0 B D + A * fq1 B D := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
private lemma peq_Q2_AB (A B : ℤ) :
    let m10 := 2 * B - 2
    let t10 := A + 3 * B + 12
    let j10 := t10 - 10
    let u10 := -2 * A - 4 * B + 4
    let up2 := u10 + 20
    let up4 := u10 + 40
    let q2n10 := (m10 - j10 + 10) * u10^2 * up2^2 * up4 - 10 * j10 * (m10 + 10) * u10 * up2 * up4 + 100 * j10 * (m10 + 10) * (u10^2 + 6 * u10 * j10 + 80 * j10)
    q2n10 * t10 * (t10 + 10) - (m10 - t10) * (m10 - t10 + 10) * u10^3 * up2^2 * up4 = 32 * (ff0 B (A^2 - 5 * B^2) + A * ff1 B (A^2 - 5 * B^2)) := by
  unfold ff0 ff1; ring

set_option maxHeartbeats 2000000 in
private lemma cert_Q2_pos_BD (B D : ℤ) (hB : 1500 ≤ B) (hD : 8120 ≤ D) :
    ff0 B D < 0 ∧ ff1 B D < 0 ∧ (5 * B^2 + D) * (ff1 B D)^2 < (ff0 B D)^2 := by
  set x : ℤ := B - 1500
  set y : ℤ := D - 8120
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hBx : B = 1500 + x := by omega
  have hDy : D = 8120 + y := by omega
  rw [hBx, hDy]
  have h1 : -ff0 (1500 + x) (8120 + y) = 203026730798215895202739200 + 25017836290274206621952 * y + 3701845720613840 * y^2 + 145660600 * y^3 + y^4 + 812760655063049319724800 * x + 100112067877941310208 * x * y + 9881933860820 * x * y^2 + 194585 * x * y^3 + 1355799394854238628000 * x^2 + 166947943763881980 * x^2 * y + 9893861325 * x^2 * y^2 + 65 * x^2 * y^3 + 1206317190611881000 * x^3 + 148505911901710 * x^3 * y + 4403280 * x^3 * y^2 + 603788378815500 * x^4 + 74318739755 * x^4 * y + 735 * x^4 * y^2 + 161191217300 * x^5 + 19839063 * x^5 * y + 17931700 * x^6 + 2207 * x^6 * y := by unfold ff0; ring
  have h2 : -ff1 (1500 + x) (8120 + y) = 60509042052875970003200 + 7453496525549305568 * y + 772303774400 * y^2 + 16454 * y^3 + 201920737595302504000 * x + 24864281349930040 * x * y + 1546967430 * x * y^2 + 11 * x * y^3 + 269549051854287000 * x^2 + 33183670002610 * x^2 * y + 1033065 * x^2 * y^2 + 179928928170500 * x^3 + 22147040875 * x^3 * y + 230 * x^3 * y^2 + 60057953500 * x^4 + 7391795 * x^4 * y + 8019300 * x^5 + 987 * x^5 * y := by unfold ff1; ring
  have h3 : (ff0 (1500 + x) (8120 + y))^2 - (5 * (1500 + x)^2 + (8120 + y)) * (ff1 (1500 + x) (8120 + y))^2 = 1389686537655023786874115790193746940067840000 + 4848376775363735662490358688191412333772800 * y + 586423096498160410611652167378177204224 * y^2 + 1333633577497639431282615722228736 * y^3 + 1246966426260832182058021120 * y^4 + 604215092301779436160 * y^5 + 157772059610560 * y^6 + 20587084 * y^7 + y^8 + 10015354728350850241268608337575218872320000 * x + 38230487444679680919688250820344231526400 * x * y + 4624468472007831595669674865590751232 * x * y^2 + 8780451182037444555676960519680 * x * y^3 + 6570688289871730241635840 * x * y^4 + 2388346677537345600 * x * y^5 + 416000117840 * x * y^6 + 27182 * x * y^7 + 32962217625133600502766585153306583040000 * x^2 + 138255316159681982925510903820418764800 * x^2 * y + 16727180978631319989793224772388864 * x^2 * y^2 + 26030663621651774394506080960 * x^2 * y^3 + 15157674353841341025360 * x^2 * y^4 + 3936788722651300 * x^2 * y^5 + 411813295 * x^2 * y^6 + 9 * x^2 * y^7 + 65498446440828709659541664987827200000 * x^3 + 303213929728955901972026136848384000 * x^3 * y + 36696889147242929958739877160320 * x^3 * y^2 + 45759916779050595114471520 * x^3 * y^3 + 19994162234233649480 * x^3 * y^4 + 3463661025850 * x^3 * y^5 + 181400 * x^3 * y^6 + 87506700169231324452199301204800000 * x^4 + 449160450474436874019995131736000 * x^4 * y + 54383818140330670745447864080 * x^4 * y^2 + 52823806297374025207300 * x^4 * y^3 + 16494547813305025 * x^4 * y^4 + 1715540625 * x^4 * y^5 + 30 * x^4 * y^6 + 82803572011164869972158022720000 * x^5 + 473450409452438177045660742400 * x^5 * y + 57355933361874161390500192 * x^5 * y^2 + 41840064600814374368 * x^5 * y^3 + 8714527265780 * x^5 * y^4 + 453540 * x^5 * y^5 + 56905117832735307052237360000 * x^6 + 364132287883919797166317200 * x^6 * y + 44141290451591509403936 * x^6 * y^2 + 23028590222162145 * x^6 * y^3 + 2879475185 * x^6 * y^4 + 50 * x^6 * y^5 + 28621811064589316485520000 * x^7 + 205890723208785760922400 * x^7 * y + 24977541319898800232 * x^7 * y^2 + 8696815792090 * x^7 * y^3 + 544040 * x^7 * y^4 + 10460914007718143800000 * x^8 + 84943286694363636000 * x^8 * y + 10313663695025780 * x^8 * y^2 + 2156736655 * x^8 * y^3 + 45 * x^8 * y^4 + 2711316229501200000 * x^9 + 24937213958784000 * x^9 * y + 3030718907520 * x^9 * y^2 + 317150 * x^9 * y^3 + 473580285440000 * x^10 + 4944936954800 * x^10 * y + 601608684 * x^10 * y^2 + 21 * x^10 * y^3 + 50141320000 * x^11 + 594676400 * x^11 * y + 72432 * x^11 * y^2 + 2440000 * x^12 + 32800 * x^12 * y + 4 * x^12 * y^2 := by unfold ff0 ff1; ring
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < -ff0 (1500 + x) (8120 + y) := by rw [h1]; positivity
    linarith
  · have : 0 < -ff1 (1500 + x) (8120 + y) := by rw [h2]; positivity
    linarith
  · have : 0 < (ff0 (1500 + x) (8120 + y))^2 - (5 * (1500 + x)^2 + (8120 + y)) * (ff1 (1500 + x) (8120 + y))^2 := by rw [h3]; positivity
    linarith

private lemma cert_Q2_big_D (m t : ℤ) (hm : 300 ≤ m)
    (hAneg : 10 * t - 15 * m - 15 < 0)
    (hD : 8120 ≤ (10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2) :
    let j := t - 1
    let u := m - 2 * j + 1
    let q2n := (m - j + 1) * u^2 * (u + 2)^2 * (u + 4) - j * (m + 1) * u * (u + 2) * (u + 4) + j * (m + 1) * (u^2 + 6 * u * j + 8 * j)
    q2n * t * (t + 1) < (m - t) * (m - t + 1) * u^3 * (u + 2)^2 * (u + 4) := by
  intro j u q2n
  set B : ℤ := 5 * m + 1
  set A : ℤ := 10 * t - 15 * m - 15
  set D : ℤ := A^2 - 5 * B^2
  have hscale : 100000000 * (q2n * t * (t + 1) - (m - t) * (m - t + 1) * u^3 * (u + 2)^2 * (u + 4)) =
      32 * (ff0 B D + A * ff1 B D) := by
    have hAB := peq_Q2_AB A B
    have h1 : 2 * B - 2 = 10 * m := by omega
    have h2 : A + 3 * B + 12 = 10 * t := by omega
    have h3 : -2 * A - 4 * B + 4 = 10 * u := by dsimp [u, j]; omega
    have h4 : A^2 - 5 * B^2 = D := rfl
    dsimp only at hAB; rw [h1, h2, h3, h4] at hAB
    rw [← hAB]; dsimp [q2n, j]; ring
  have ⟨hf0, hf1, hN⟩ := cert_Q2_pos_BD B D (by omega) hD
  have hA2 : 5 * B^2 + D = A^2 := by dsimp [D]; ring
  rw [hA2] at hN
  have hfac : (-ff0 B D + A * ff1 B D) * (-ff0 B D - A * ff1 B D) = (ff0 B D)^2 - A^2 * (ff1 B D)^2 := by ring
  have hsum : 0 < -ff0 B D + A * ff1 B D := by nlinarith
  have hneg : ff0 B D + A * ff1 B D < 0 := by nlinarith
  linarith

private def pA0 (B D : ℤ) : ℤ := 256 + 384 * D + 16 * D^2 - 1024 * B - 768 * B * D + 3456 * B^2 + 544 * B^2 * D - 4864 * B^3 + 2576 * B^4
private def pA1 (B D : ℤ) : ℤ := -512 - 128 * D + 1536 * B + 128 * B * D - 2176 * B^2 + 1152 * B^3
private def pB0 (B D : ℤ) : ℤ := 557568 + 2720 * D - 8 * D^2 - 160512 * B + 1520 * B * D + 13728 * B^2 - 320 * B^2 * D + 10608 * B^3 - 1592 * B^4
private def pB1 (B D : ℤ) : ℤ := -92928 + 192 * D + 5504 * B - 72 * B * D + 4736 * B^2 - 712 * B^3
private def pC0 (B D : ℤ) : ℤ := 79870976 + 33022976 * D + 192064 * D^2 + 307203840 * B + 52929152 * B * D + 47856 * B * D^2 + 585589760 * B^2 + 25793408 * B^2 * D + 513288320 * B^3 + 3653664 * B^3 * D + 187285440 * B^4 + 22759664 * B^5
private def pC1 (B D : ℤ) : ℤ := 89601792 + 4480128 * D - 16 * D^2 + 237435392 * B + 3680384 * B * D + 223683712 * B^2 + 639328 * B^2 * D + 83122432 * B^3 + 10156272 * B^4

private lemma peq_Qlo_AB (A B : ℤ) :
    let m10 := 2 * B - 2
    let t10 := A + 3 * B + 12
    let j10 := t10 - 10
    let u10 := -2 * A - 4 * B + 4
    let up2 := u10 + 20
    let up4 := u10 + 40
    let q2n10 := (m10 - j10 + 10) * u10^2 * up2^2 * up4 - 10 * j10 * (m10 + 10) * u10 * up2 * up4 + 100 * j10 * (m10 + 10) * (u10^2 + 6 * u10 * j10 + 80 * j10)
    let qlon10 := q2n10 * u10^4 - 1000 * j10 * (m10 + 10) * (u10^2 + 20 * j10 * u10 + 60 * j10^2) * up2^2 * up4
    qlon10 * t10 * (t10 + 10) - (m10 - t10) * (m10 - t10 + 10) * u10^7 * up2^2 * up4 - u10^4 * up2^2 * up4 * (m10 - t10 + 10) * (t10 + 10) =
      128 * (gg0 B (A^2 - 5 * B^2) + A * gg1 B (A^2 - 5 * B^2)) := by
  intro m10 t10 j10 u10 up2 up4 q2n10 qlon10
  set D : ℤ := A^2 - 5 * B^2
  have hsplit : qlon10 * t10 * (t10 + 10) - (m10 - t10) * (m10 - t10 + 10) * u10^7 * up2^2 * up4 - u10^4 * up2^2 * up4 * (m10 - t10 + 10) * (t10 + 10) =
      (q2n10 * t10 * (t10 + 10) - (m10 - t10) * (m10 - t10 + 10) * u10^3 * up2^2 * up4) * u10^4 -
      (up2^2 * up4 * (t10 + 10)) * (1000 * j10 * (m10 + 10) * t10 * (u10^2 + 20 * j10 * u10 + 60 * j10^2) + u10^4 * (m10 - t10 + 10)) := by
    dsimp [qlon10]; ring
  have hP := peq_Q2_AB A B
  have hA_eq : u10^4 = pA0 B D + A * pA1 B D := by dsimp [u10, D]; unfold pA0 pA1; ring
  have hB_eq : up2^2 * up4 * (t10 + 10) = pB0 B D + A * pB1 B D := by dsimp [up2, up4, u10, t10, D]; unfold pB0 pB1; ring
  have hC_eq : 1000 * j10 * (m10 + 10) * t10 * (u10^2 + 20 * j10 * u10 + 60 * j10^2) + u10^4 * (m10 - t10 + 10) = pC0 B D + A * pC1 B D := by
    dsimp [m10, t10, j10, u10, D]; unfold pC0 pC1; ring
  have h0_eq : 32 * (ff0 B D * pA0 B D + (5 * B^2 + D) * ff1 B D * pA1 B D) - (pB0 B D * pC0 B D + (5 * B^2 + D) * pB1 B D * pC1 B D) = 128 * gg0 B D := by
    unfold ff0 ff1 pA0 pA1 pB0 pB1 pC0 pC1 gg0; ring
  have h1_eq : 32 * (ff0 B D * pA1 B D + ff1 B D * pA0 B D) - (pB0 B D * pC1 B D + pB1 B D * pC0 B D) = 128 * gg1 B D := by
    unfold ff0 ff1 pA0 pA1 pB0 pB1 pC0 pC1 gg1; ring
  rw [hsplit]; dsimp only at hP; rw [hP, hC_eq, hA_eq, hB_eq]
  have hA2 : A^2 = 5 * B^2 + D := by dsimp [D]; ring
  calc 32 * (ff0 B D + A * ff1 B D) * (pA0 B D + A * pA1 B D) - (pB0 B D + A * pB1 B D) * (pC0 B D + A * pC1 B D)
      = (32 * (ff0 B D * pA0 B D + A^2 * ff1 B D * pA1 B D) - (pB0 B D * pC0 B D + A^2 * pB1 B D * pC1 B D)) +
        A * (32 * (ff0 B D * pA1 B D + ff1 B D * pA0 B D) - (pB0 B D * pC1 B D + pB1 B D * pC0 B D)) := by ring
    _ = (32 * (ff0 B D * pA0 B D + (5 * B^2 + D) * ff1 B D * pA1 B D) - (pB0 B D * pC0 B D + (5 * B^2 + D) * pB1 B D * pC1 B D)) +
        A * (32 * (ff0 B D * pA1 B D + ff1 B D * pA0 B D) - (pB0 B D * pC1 B D + pB1 B D * pC0 B D)) := by rw [hA2]
    _ = 128 * gg0 B D + A * (128 * gg1 B D) := by rw [h0_eq, h1_eq]
    _ = 128 * (gg0 B D + A * gg1 B D) := by ring

private def Aup (B D : ℤ) : ℤ := 951486487566408 - 86685271936 * B + 1653879158 * B * D + 72392604 * B * D^2 + 301112 * B * D^3 + 24378330084 * B^2 - 364427494 * B^2 * D - 17803304 * B^2 * D^2 + 5854186174 * B^3 + 169123740 * B^3 * D + 1546868 * B^3 * D^2 - 223489036 * B^4 - 36198980 * B^4 * D + 13992240 * B^5 + 2842588 * B^5 * D
private def Glo (B D : ℤ) : ℤ := -408122908839644095 - 38782740336 * B + 477828338 * B * D + 24905376 * B * D^2 + 84552 * B * D^3 + 10901990428 * B^2 - 152982195 * B^2 * D - 6343012 * B^2 * D^2 + 2618068422 * B^3 + 75008684 * B^3 * D + 564656 * B^3 * D^2 - 99947344 * B^4 - 16188676 * B^4 * D + 6257520 * B^5 + 1271244 * B^5 * D

set_option maxHeartbeats 1000000 in
private lemma cert_Qlo_pos_BD (B D : ℤ) (hB : 125000 ≤ B) (hDge : 0 ≤ D) (hDle : D ≤ 8020) :
    gg0 B D < 0 ∧ gg1 B D < 0 ∧ (gg0 B D)^2 < (5 * B^2 + D) * (gg1 B D)^2 := by
  have hBpos : (0 : ℤ) < B := by omega
  have hDpow : ∀ k : ℕ, 0 ≤ D^k ∧ D^k ≤ (8020 : ℤ)^k := fun k =>
    ⟨pow_nonneg hDge k, pow_le_pow_left₀ hDge hDle k⟩
  have htail_mg0_lb : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 + (-86685271936 + 1653879158 * D + 72392604 * D^2 + 301112 * D^3) * B^6 + (24378330084 - 364427494 * D - 17803304 * D^2) * B^7 + (5854186174 + 169123740 * D + 1546868 * D^2) * B^8 + (-223489036 - 36198980 * D) * B^9 ≥ (-290539382111 : ℤ) * B^9 := by
    have hB0pow : ∀ i ≤ 9, B^i * (125000 : ℤ)^(9 - i) ≤ B^9 := by
      intro i hi
      calc B^i * (125000 : ℤ)^(9 - i) ≤ B^i * B^(9 - i) := by gcongr
        _ = B^9 := by rw [← pow_add]; congr 1; omega
    have hb_0 : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) ≥ (-1070868459184358425600 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2, (hDpow 6).1, (hDpow 6).2]
    have hs_0 : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 ≥ (-1070868459184358425600 : ℤ) * B^0 := by gcongr
    have hsc_0 : (-1070868459184358425600 : ℤ) * B^9 ≤ (-1070868459184358425600 : ℤ) * B^0 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 0 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-1070868459184358425600 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1 : ℤ) by norm_num)
      linarith only [h2]
    have hb_1 : (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) ≥ (-123394178440906584000000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_1 : (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 ≥ (-123394178440906584000000 : ℤ) * B^1 := by gcongr
    have hsc_1 : (-15424272305113323000000000000 : ℤ) * B^9 ≤ (-123394178440906584000000 : ℤ) * B^1 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 1 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-123394178440906584000000 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (125000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_2 : (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) ≥ (-4518827653314225920 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_2 : (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 ≥ (-4518827653314225920 : ℤ) * B^2 := by gcongr
    have hsc_2 : (-70606682083034780000000000000 : ℤ) * B^9 ≤ (-4518827653314225920 : ℤ) * B^2 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 2 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-4518827653314225920 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (15625000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_3 : (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) ≥ (-811504808863941136000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_3 : (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 ≥ (-811504808863941136000 : ℤ) * B^3 := by gcongr
    have hsc_3 : (-1584970329812385031250000000000000000 : ℤ) * B^9 ≤ (-811504808863941136000 : ℤ) * B^3 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 3 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-811504808863941136000 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1953125000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_4 : (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) ≥ (-273065334544864 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_4 : (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 ≥ (-273065334544864 : ℤ) * B^4 := by gcongr
    have hsc_4 : (-66666341441617187500000000000000000 : ℤ) * B^9 ≤ (-273065334544864 : ℤ) * B^4 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 4 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-273065334544864 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (244140625000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_5 : (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) ≥ (-1553003204597186400 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_5 : (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 ≥ (-1553003204597186400 : ℤ) * B^5 := by gcongr
    have hsc_5 : (-47393896624669995117187500000000000000000000 : ℤ) * B^9 ≤ (-1553003204597186400 : ℤ) * B^5 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 5 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-1553003204597186400 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (30517578125000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_6 : (-86685271936 + 1653879158 * D + 72392604 * D^2 + 301112 * D^3) ≥ (-86685271936 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_6 : (-86685271936 + 1653879158 * D + 72392604 * D^2 + 301112 * D^3) * B^6 ≥ (-86685271936 : ℤ) * B^6 := by gcongr
    have hsc_6 : (-330678069824218750000000000000000000000000 : ℤ) * B^9 ≤ (-86685271936 : ℤ) * B^6 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 6 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-86685271936 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (3814697265625000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_7 : (24378330084 - 364427494 * D - 17803304 * D^2) ≥ (-1148038343103480 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2]
    have hs_7 : (24378330084 - 364427494 * D - 17803304 * D^2) * B^7 ≥ (-1148038343103480 : ℤ) * B^7 := by gcongr
    have hsc_7 : (-547427341033687591552734375000000000000000000000000 : ℤ) * B^9 ≤ (-1148038343103480 : ℤ) * B^7 * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 7 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-1148038343103480 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (476837158203125000000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_8 : (5854186174 + 169123740 * D + 1546868 * D^2) ≥ (0 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2]
    have hs_8 : (5854186174 + 169123740 * D + 1546868 * D^2) * B^8 ≥ (0 : ℤ) * B^8 := by gcongr
    have hsc_8 : (0 : ℤ) ≤ (0 : ℤ) * B^8 * (7450580596923828125000000000000000000000000000 : ℤ) := by positivity
    have hb_9 : (-223489036 - 36198980 * D) ≥ (-290539308636 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2]
    have hs_9 : (-223489036 - 36198980 * D) * B^9 ≥ (-290539308636 : ℤ) * B^9 := by gcongr
    have hsc_9 : (-2164686535567045211791992187500000000000000000000000000000 : ℤ) * B^9 ≤ (-290539308636 : ℤ) * B^9 * (7450580596923828125000000000000000000000000000 : ℤ) := by ring_nf; exact le_refl _
    have hsum1 : (-290539382111 : ℤ) * B^9 * (7450580596923828125000000000000000000000000000 : ℤ) ≤ ((-1070868459184358425600 : ℤ) * B^0 + (-123394178440906584000000 : ℤ) * B^1 + (-4518827653314225920 : ℤ) * B^2 + (-811504808863941136000 : ℤ) * B^3 + (-273065334544864 : ℤ) * B^4 + (-1553003204597186400 : ℤ) * B^5 + (-86685271936 : ℤ) * B^6 + (-1148038343103480 : ℤ) * B^7 + (0 : ℤ) * B^8 + (-290539308636 : ℤ) * B^9) * (7450580596923828125000000000000000000000000000 : ℤ) := by
      have hBp : (0 : ℤ) ≤ B^9 := by positivity
      linarith only [hBp, hsc_0, hsc_1, hsc_2, hsc_3, hsc_4, hsc_5, hsc_6, hsc_7, hsc_8, hsc_9]
    have hsum2 : ((346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 + (-86685271936 + 1653879158 * D + 72392604 * D^2 + 301112 * D^3) * B^6 + (24378330084 - 364427494 * D - 17803304 * D^2) * B^7 + (5854186174 + 169123740 * D + 1546868 * D^2) * B^8 + (-223489036 - 36198980 * D) * B^9) ≥ ((-1070868459184358425600 : ℤ) * B^0 + (-123394178440906584000000 : ℤ) * B^1 + (-4518827653314225920 : ℤ) * B^2 + (-811504808863941136000 : ℤ) * B^3 + (-273065334544864 : ℤ) * B^4 + (-1553003204597186400 : ℤ) * B^5 + (-86685271936 : ℤ) * B^6 + (-1148038343103480 : ℤ) * B^7 + (0 : ℤ) * B^8 + (-290539308636 : ℤ) * B^9) := by linarith only [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5, hs_6, hs_7, hs_8, hs_9]
    linarith only [hsum1, hsum2]
  have hmg0_eq : -gg0 B D = (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 + (-86685271936 + 1653879158 * D + 72392604 * D^2 + 301112 * D^3) * B^6 + (24378330084 - 364427494 * D - 17803304 * D^2) * B^7 + (5854186174 + 169123740 * D + 1546868 * D^2) * B^8 + (-223489036 - 36198980 * D) * B^9 + (13992240 + 2842588 * D) * B^10 := by unfold gg0; ring
  have hmg0_pos : 0 < -gg0 B D := by
    have hfac : (13992240 + 2842588 * D) * B^10 + (-290539382111 : ℤ) * B^9 = ((13992240 + 2842588 * D) * B + (-290539382111 : ℤ)) * B^9 := by ring
    have hin : 0 < (13992240 + 2842588 * D) * B + (-290539382111 : ℤ) := by nlinarith only [hB, hDge]
    have htop : 0 < (13992240 + 2842588 * D) * B^10 + (-290539382111 : ℤ) * B^9 := by rw [hfac]; positivity
    linarith only [hmg0_eq, htail_mg0_lb, htop]
  have htail_mg0_ub : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 ≤ (951486487566408 : ℤ) * B^5 := by
    have hB0pow : ∀ i ≤ 5, B^i * (125000 : ℤ)^(5 - i) ≤ B^5 := by
      intro i hi
      calc B^i * (125000 : ℤ)^(5 - i) ≤ B^i * B^(5 - i) := by gcongr
        _ = B^5 := by rw [← pow_add]; congr 1; omega
    have hb_0 : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) ≤ (1198714508760962842510336 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2, (hDpow 6).1, (hDpow 6).2]
    have hs_0 : (346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 ≤ (1198714508760962842510336 : ℤ) * B^0 := by gcongr
    have hsc_0 : (1198714508760962842510336 : ℤ) * B^0 * (30517578125000000000000000 : ℤ) ≤ (1198714508760962842510336 : ℤ) * B^5 := by
      have hbi := hB0pow 0 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonneg_left hbi (show (0 : ℤ) ≤ (1198714508760962842510336 : ℤ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1 : ℤ) by norm_num)
      linarith only [h2]
    have hb_1 : (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) ≤ (40017933496078501376 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_1 : (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 ≤ (40017933496078501376 : ℤ) * B^1 := by gcongr
    have hsc_1 : (40017933496078501376 : ℤ) * B^1 * (30517578125000000000000000 : ℤ) ≤ (5002241687009812672000000 : ℤ) * B^5 := by
      have hbi := hB0pow 1 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonneg_left hbi (show (0 : ℤ) ≤ (40017933496078501376 : ℤ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (125000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_2 : (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) ≤ (26822282653096484098816 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_2 : (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 ≤ (26822282653096484098816 : ℤ) * B^2 := by gcongr
    have hsc_2 : (26822282653096484098816 : ℤ) * B^2 * (30517578125000000000000000 : ℤ) ≤ (419098166454632564044000000000000 : ℤ) * B^5 := by
      have hbi := hB0pow 2 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonneg_left hbi (show (0 : ℤ) ≤ (26822282653096484098816 : ℤ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (15625000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_3 : (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) ≤ (109701390095701376 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_3 : (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 ≤ (109701390095701376 : ℤ) * B^3 := by gcongr
    have hsc_3 : (109701390095701376 : ℤ) * B^3 * (30517578125000000000000000 : ℤ) ≤ (214260527530666750000000000000000 : ℤ) * B^5 := by
      have hbi := hB0pow 3 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonneg_left hbi (show (0 : ℤ) ≤ (109701390095701376 : ℤ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1953125000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_4 : (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) ≤ (107484541248105676000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_4 : (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 ≤ (107484541248105676000 : ℤ) * B^4 := by gcongr
    have hsc_4 : (107484541248105676000 : ℤ) * B^4 * (30517578125000000000000000 : ℤ) ≤ (26241343078150799804687500000000000000000 : ℤ) * B^5 := by
      have hbi := hB0pow 4 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonneg_left hbi (show (0 : ℤ) ≤ (107484541248105676000 : ℤ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (244140625000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_5 : (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) ≤ (91610136827664 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_5 : (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5 ≤ (91610136827664 : ℤ) * B^5 := by gcongr
    have hsc_5 : (91610136827664 : ℤ) * B^5 * (30517578125000000000000000 : ℤ) ≤ (2795719507680175781250000000000000000000 : ℤ) * B^5 := by ring_nf; exact le_refl _
    have hsum1 : ((1198714508760962842510336 : ℤ) * B^0 + (40017933496078501376 : ℤ) * B^1 + (26822282653096484098816 : ℤ) * B^2 + (109701390095701376 : ℤ) * B^3 + (107484541248105676000 : ℤ) * B^4 + (91610136827664 : ℤ) * B^5) * (30517578125000000000000000 : ℤ) ≤ (951486487566408 : ℤ) * B^5 * (30517578125000000000000000 : ℤ) := by
      have hBp : (0 : ℤ) ≤ B^5 := by positivity
      linarith only [hBp, hsc_0, hsc_1, hsc_2, hsc_3, hsc_4, hsc_5]
    have hsum2 : ((346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5) ≤ ((1198714508760962842510336 : ℤ) * B^0 + (40017933496078501376 : ℤ) * B^1 + (26822282653096484098816 : ℤ) * B^2 + (109701390095701376 : ℤ) * B^3 + (107484541248105676000 : ℤ) * B^4 + (91610136827664 : ℤ) * B^5) := by linarith only [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5]
    linarith only [hsum1, hsum2]
  have hmg0_ub : -gg0 B D ≤ Aup B D * B^5 := by
    have heq : Aup B D * B^5 - (-gg0 B D) = (951486487566408 : ℤ) * B^5 - ((346982608896 + 76050006272 * D - 3431764544 * D^2 - 84009296 * D^3 - 248316 * D^4 + 4048 * D^5 + 4 * D^6) * B^0 + (1243744859136 + 48771824192 * D + 4171782016 * D^2 + 77055812 * D^3 - 344630 * D^4 - 3676 * D^5) * B^1 + (1810958978816 - 154562183776 * D - 3798224576 * D^2 - 8283974 * D^3 + 484372 * D^4 + 748 * D^5) * B^2 + (825741466176 + 33228636320 * D + 1701389772 * D^2 - 12065282 * D^3 - 194648 * D^4) * B^3 + (-736231359264 - 33956247280 * D + 66114990 * D^2 + 10165620 * D^3 + 24712 * D^4) * B^4 + (24421442464 + 11419665260 * D - 115340326 * D^2 - 2996192 * D^3) * B^5) := by unfold Aup gg0; ring
    linarith only [heq, htail_mg0_ub]
  have htail_mg1_lb : (335369901056 + 1250729152 * D + 552543856 * D^2 + 7715396 * D^3 - 24543 * D^4 - 216 * D^5) * B^0 + (685594888192 - 33624103840 * D - 756835856 * D^2 - 2109186 * D^3 + 61272 * D^4 + 76 * D^5) * B^1 + (334240909248 + 13932882576 * D + 413962676 * D^2 - 2432317 * D^3 - 32012 * D^4) * B^2 + (-334445429536 - 11306076224 * D - 5120438 * D^2 + 2427580 * D^3 + 4784 * D^4) * B^3 + (10524093600 + 4016738316 * D - 36783233 * D^2 - 786580 * D^3) * B^4 ≥ (-408122908839644095 : ℤ) * B^4 := by
    have hB0pow : ∀ i ≤ 4, B^i * (125000 : ℤ)^(4 - i) ≤ B^4 := by
      intro i hi
      calc B^i * (125000 : ℤ)^(4 - i) ≤ B^i * B^(4 - i) := by gcongr
        _ = B^4 := by rw [← pow_add]; congr 1; omega
    have hb_0 : (335369901056 + 1250729152 * D + 552543856 * D^2 + 7715396 * D^3 - 24543 * D^4 - 216 * D^5) ≥ (-7268342260674826080000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_0 : (335369901056 + 1250729152 * D + 552543856 * D^2 + 7715396 * D^3 - 24543 * D^4 - 216 * D^5) * B^0 ≥ (-7268342260674826080000 : ℤ) * B^0 := by gcongr
    have hsc_0 : (-7268342260674826080000 : ℤ) * B^4 ≤ (-7268342260674826080000 : ℤ) * B^0 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 0 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-7268342260674826080000 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1 : ℤ) by norm_num)
      linarith only [h2]
    have hb_1 : (685594888192 - 33624103840 * D - 756835856 * D^2 - 2109186 * D^3 + 61272 * D^4 + 76 * D^5) ≥ (-1136972421604147200 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_1 : (685594888192 - 33624103840 * D - 756835856 * D^2 - 2109186 * D^3 + 61272 * D^4 + 76 * D^5) * B^1 ≥ (-1136972421604147200 : ℤ) * B^1 := by gcongr
    have hsc_1 : (-142121552700518400000000 : ℤ) * B^4 ≤ (-1136972421604147200 : ℤ) * B^1 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 1 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-1136972421604147200 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (125000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_2 : (334240909248 + 13932882576 * D + 413962676 * D^2 - 2432317 * D^3 - 32012 * D^4) ≥ (-133691998534375656000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_2 : (334240909248 + 13932882576 * D + 413962676 * D^2 - 2432317 * D^3 - 32012 * D^4) * B^2 ≥ (-133691998534375656000 : ℤ) * B^2 := by gcongr
    have hsc_2 : (-2088937477099619625000000000000 : ℤ) * B^4 ≤ (-133691998534375656000 : ℤ) * B^2 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 2 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-133691998534375656000 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (15625000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_3 : (-334445429536 - 11306076224 * D - 5120438 * D^2 + 2427580 * D^3 + 4784 * D^4) ≥ (-420357797081216 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_3 : (-334445429536 - 11306076224 * D - 5120438 * D^2 + 2427580 * D^3 + 4784 * D^4) * B^3 ≥ (-420357797081216 : ℤ) * B^3 := by gcongr
    have hsc_3 : (-821011322424250000000000000000 : ℤ) * B^4 ≤ (-420357797081216 : ℤ) * B^3 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 3 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-420357797081216 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1953125000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_4 : (10524093600 + 4016738316 * D - 36783233 * D^2 - 786580 * D^3) ≥ (-408122896920493200 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_4 : (10524093600 + 4016738316 * D - 36783233 * D^2 - 786580 * D^3) * B^4 ≥ (-408122896920493200 : ℤ) * B^4 := by gcongr
    have hsc_4 : (-99639379130979785156250000000000000000 : ℤ) * B^4 ≤ (-408122896920493200 : ℤ) * B^4 * (244140625000000000000 : ℤ) := by ring_nf; exact le_refl _
    have hsum1 : (-408122908839644095 : ℤ) * B^4 * (244140625000000000000 : ℤ) ≤ ((-7268342260674826080000 : ℤ) * B^0 + (-1136972421604147200 : ℤ) * B^1 + (-133691998534375656000 : ℤ) * B^2 + (-420357797081216 : ℤ) * B^3 + (-408122896920493200 : ℤ) * B^4) * (244140625000000000000 : ℤ) := by
      have hBp : (0 : ℤ) ≤ B^4 := by positivity
      linarith only [hBp, hsc_0, hsc_1, hsc_2, hsc_3, hsc_4]
    have hsum2 : ((335369901056 + 1250729152 * D + 552543856 * D^2 + 7715396 * D^3 - 24543 * D^4 - 216 * D^5) * B^0 + (685594888192 - 33624103840 * D - 756835856 * D^2 - 2109186 * D^3 + 61272 * D^4 + 76 * D^5) * B^1 + (334240909248 + 13932882576 * D + 413962676 * D^2 - 2432317 * D^3 - 32012 * D^4) * B^2 + (-334445429536 - 11306076224 * D - 5120438 * D^2 + 2427580 * D^3 + 4784 * D^4) * B^3 + (10524093600 + 4016738316 * D - 36783233 * D^2 - 786580 * D^3) * B^4) ≥ ((-7268342260674826080000 : ℤ) * B^0 + (-1136972421604147200 : ℤ) * B^1 + (-133691998534375656000 : ℤ) * B^2 + (-420357797081216 : ℤ) * B^3 + (-408122896920493200 : ℤ) * B^4) := by linarith only [hs_0, hs_1, hs_2, hs_3, hs_4]
    linarith only [hsum1, hsum2]
  have hmg1_lb : Glo B D * B^4 ≤ -gg1 B D := by
    have heq : -gg1 B D - Glo B D * B^4 = ((335369901056 + 1250729152 * D + 552543856 * D^2 + 7715396 * D^3 - 24543 * D^4 - 216 * D^5) * B^0 + (685594888192 - 33624103840 * D - 756835856 * D^2 - 2109186 * D^3 + 61272 * D^4 + 76 * D^5) * B^1 + (334240909248 + 13932882576 * D + 413962676 * D^2 - 2432317 * D^3 - 32012 * D^4) * B^2 + (-334445429536 - 11306076224 * D - 5120438 * D^2 + 2427580 * D^3 + 4784 * D^4) * B^3 + (10524093600 + 4016738316 * D - 36783233 * D^2 - 786580 * D^3) * B^4) - (-408122908839644095 : ℤ) * B^4 := by unfold Glo gg1; ring
    linarith only [heq, htail_mg1_lb]
  have htail_Glo_pos : (-408122908839644095) * B^0 + (-38782740336 + 477828338 * D + 24905376 * D^2 + 84552 * D^3) * B^1 + (10901990428 - 152982195 * D - 6343012 * D^2) * B^2 + (2618068422 + 75008684 * D + 564656 * D^2) * B^3 + (-99947344 - 16188676 * D) * B^4 ≥ (-129933155054 : ℤ) * B^4 := by
    have hB0pow : ∀ i ≤ 4, B^i * (125000 : ℤ)^(4 - i) ≤ B^4 := by
      intro i hi
      calc B^i * (125000 : ℤ)^(4 - i) ≤ B^i * B^(4 - i) := by gcongr
        _ = B^4 := by rw [← pow_add]; congr 1; omega
    have hb_0 : (-408122908839644095) ≥ (-408122908839644095 : ℤ) := by norm_num
    have hs_0 : (-408122908839644095) * B^0 ≥ (-408122908839644095 : ℤ) * B^0 := by gcongr
    have hsc_0 : (-408122908839644095 : ℤ) * B^4 ≤ (-408122908839644095 : ℤ) * B^0 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 0 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-408122908839644095 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1 : ℤ) by norm_num)
      linarith only [h2]
    have hb_1 : (-38782740336 + 477828338 * D + 24905376 * D^2 + 84552 * D^3) ≥ (-38782740336 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_1 : (-38782740336 + 477828338 * D + 24905376 * D^2 + 84552 * D^3) * B^1 ≥ (-38782740336 : ℤ) * B^1 := by gcongr
    have hsc_1 : (-4847842542000000 : ℤ) * B^4 ≤ (-38782740336 : ℤ) * B^1 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 1 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-38782740336 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (125000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_2 : (10901990428 - 152982195 * D - 6343012 * D^2) ≥ (-409211986248700 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2]
    have hs_2 : (10901990428 - 152982195 * D - 6343012 * D^2) * B^2 ≥ (-409211986248700 : ℤ) * B^2 := by gcongr
    have hsc_2 : (-6393937285135937500000000 : ℤ) * B^4 ≤ (-409211986248700 : ℤ) * B^2 * (244140625000000000000 : ℤ) := by
      have hbi := hB0pow 2 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-409211986248700 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (15625000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_3 : (2618068422 + 75008684 * D + 564656 * D^2) ≥ (0 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2]
    have hs_3 : (2618068422 + 75008684 * D + 564656 * D^2) * B^3 ≥ (0 : ℤ) * B^3 := by gcongr
    have hsc_3 : (0 : ℤ) ≤ (0 : ℤ) * B^3 * (244140625000000000000 : ℤ) := by positivity
    have hb_4 : (-99947344 - 16188676 * D) ≥ (-129933128864 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2]
    have hs_4 : (-99947344 - 16188676 * D) * B^4 ≥ (-129933128864 : ℤ) * B^4 := by gcongr
    have hsc_4 : (-31721955289062500000000000000000 : ℤ) * B^4 ≤ (-129933128864 : ℤ) * B^4 * (244140625000000000000 : ℤ) := by ring_nf; exact le_refl _
    have hsum1 : (-129933155054 : ℤ) * B^4 * (244140625000000000000 : ℤ) ≤ ((-408122908839644095 : ℤ) * B^0 + (-38782740336 : ℤ) * B^1 + (-409211986248700 : ℤ) * B^2 + (0 : ℤ) * B^3 + (-129933128864 : ℤ) * B^4) * (244140625000000000000 : ℤ) := by
      have hBp : (0 : ℤ) ≤ B^4 := by positivity
      linarith only [hBp, hsc_0, hsc_1, hsc_2, hsc_3, hsc_4]
    have hsum2 : ((-408122908839644095) * B^0 + (-38782740336 + 477828338 * D + 24905376 * D^2 + 84552 * D^3) * B^1 + (10901990428 - 152982195 * D - 6343012 * D^2) * B^2 + (2618068422 + 75008684 * D + 564656 * D^2) * B^3 + (-99947344 - 16188676 * D) * B^4) ≥ ((-408122908839644095 : ℤ) * B^0 + (-38782740336 : ℤ) * B^1 + (-409211986248700 : ℤ) * B^2 + (0 : ℤ) * B^3 + (-129933128864 : ℤ) * B^4) := by linarith only [hs_0, hs_1, hs_2, hs_3, hs_4]
    linarith only [hsum1, hsum2]
  have hGlo_eq : Glo B D = (-408122908839644095) * B^0 + (-38782740336 + 477828338 * D + 24905376 * D^2 + 84552 * D^3) * B^1 + (10901990428 - 152982195 * D - 6343012 * D^2) * B^2 + (2618068422 + 75008684 * D + 564656 * D^2) * B^3 + (-99947344 - 16188676 * D) * B^4 + (6257520 + 1271244 * D) * B^5 := by unfold Glo; ring
  have hGlo_pos : 0 < Glo B D := by
    have hfac : (6257520 + 1271244 * D) * B^5 + (-129933155054 : ℤ) * B^4 = ((6257520 + 1271244 * D) * B + (-129933155054 : ℤ)) * B^4 := by ring
    have hin : 0 < (6257520 + 1271244 * D) * B + (-129933155054 : ℤ) := by nlinarith only [hB, hDge]
    have htop : 0 < (6257520 + 1271244 * D) * B^5 + (-129933155054 : ℤ) * B^4 := by rw [hfac]; positivity
    linarith only [hGlo_eq, htail_Glo_pos, htop]
  have hmg1_pos : 0 < -gg1 B D := by
    have h1 : 0 < Glo B D * B^4 := by positivity
    linarith only [h1, hmg1_lb]
  have htail_Ntr : (166564308719732444177858726268369025 * D) * B^0 + (31656249597401831998081431840 * D - 390025382461145292850728220 * D^2 - 20328908997730119784309440 * D^3 - 69015216376419175040880 * D^4) * B^1 + (832820638272126199429008053131822661 - 8898702587133685051632052424 * D + 124871039785162597670893914 * D^2 + 5177455313011996979577852 * D^3 + 17242672320911232 * D^4 + 701080436970528 * D^5 + 4211598703104 * D^6 + 7149040704 * D^7) * B^2 + (158446207716845407111084610976 - 4090262445121377443957433824 * D - 163007808477592008267349656 * D^2 - 806546299471439977046332 * D^3 - 11838329749972240 * D^4 - 341820098768304 * D^5 - 1072628701248 * D^6) * B^3 + (-44539911753333515188617886760 + 706630498642032291822083410 * D + 39135098013903071389654192 * D^2 - 57646592861794391 * D^3 + 3928025221294824 * D^4 + 58505439676816 * D^5 + 40562355200 * D^6) * B^4 + (-10696077358965380638219159716 - 311557103017206846020019512 * D - 3345080710336990481529152 * D^2 - 26520511954098216 * D^3 - 859576653104016 * D^4 - 4542375992192 * D^5) * B^5 + (408333300785273744833938848 + 66138579730612149641490868 * D - 208915898779620503 * D^2 + 3522325795273824 * D^3 + 116906365407440 * D^4 + 79675750400 * D^5) * B^6 + (-25564999492897975058574464 - 5193647288840607403681156 * D + 12931375609164104 * D^2 - 222751338300248 * D^3 - 7034528099744 * D^4) * B^7 + (-750819164936048 - 151324652478576 * D - 47812102136 * D^2 + 3128464 * D^3 - 2448 * D^4) * B^8 + (-17661947045872 - 3682487246464 * D - 82107832 * D^2 - 78944 * D^3) * B^9 + (-192131182736 - 39563356064 * D + 2307520 * D^2 - 592 * D^3) * B^10 ≥ (-659777431954717 : ℤ) * B^10 := by
    have hB0pow : ∀ i ≤ 10, B^i * (125000 : ℤ)^(10 - i) ≤ B^10 := by
      intro i hi
      calc B^i * (125000 : ℤ)^(10 - i) ≤ B^i * B^(10 - i) := by gcongr
        _ = B^10 := by rw [← pow_add]; congr 1; omega
    have hb_0 : (166564308719732444177858726268369025 * D) ≥ (0 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2]
    have hs_0 : (166564308719732444177858726268369025 * D) * B^0 ≥ (0 : ℤ) * B^0 := by gcongr
    have hsc_0 : (0 : ℤ) ≤ (0 : ℤ) * B^0 * (931322574615478515625000000000000000000000000000000 : ℤ) := by positivity
    have hb_1 : (31656249597401831998081431840 * D - 390025382461145292850728220 * D^2 - 20328908997730119784309440 * D^3 - 69015216376419175040880 * D^4) ≥ (-296035554282921124376164427593922008000 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_1 : (31656249597401831998081431840 * D - 390025382461145292850728220 * D^2 - 20328908997730119784309440 * D^3 - 69015216376419175040880 * D^4) * B^1 ≥ (-296035554282921124376164427593922008000 : ℤ) * B^1 := by gcongr
    have hsc_1 : (-37004444285365140547020553449240251000000000 : ℤ) * B^10 ≤ (-296035554282921124376164427593922008000 : ℤ) * B^1 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 1 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-296035554282921124376164427593922008000 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (125000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_2 : (832820638272126199429008053131822661 - 8898702587133685051632052424 * D + 124871039785162597670893914 * D^2 + 5177455313011996979577852 * D^3 + 17242672320911232 * D^4 + 701080436970528 * D^5 + 4211598703104 * D^6 + 7149040704 * D^7) ≥ (-71367594748812154114089060440480 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2, (hDpow 6).1, (hDpow 6).2, (hDpow 7).1, (hDpow 7).2]
    have hs_2 : (832820638272126199429008053131822661 - 8898702587133685051632052424 * D + 124871039785162597670893914 * D^2 + 5177455313011996979577852 * D^3 + 17242672320911232 * D^4 + 701080436970528 * D^5 + 4211598703104 * D^6 + 7149040704 * D^7) * B^2 ≥ (-71367594748812154114089060440480 : ℤ) * B^2 := by gcongr
    have hsc_2 : (-1115118667950189908032641569382500000000000 : ℤ) * B^10 ≤ (-71367594748812154114089060440480 : ℤ) * B^2 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 2 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-71367594748812154114089060440480 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (15625000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_3 : (158446207716845407111084610976 - 4090262445121377443957433824 * D - 163007808477592008267349656 * D^2 - 806546299471439977046332 * D^3 - 11838329749972240 * D^4 - 341820098768304 * D^5 - 1072628701248 * D^6) ≥ (-723391947483693229232761545314106880 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2, (hDpow 6).1, (hDpow 6).2]
    have hs_3 : (158446207716845407111084610976 - 4090262445121377443957433824 * D - 163007808477592008267349656 * D^2 - 806546299471439977046332 * D^3 - 11838329749972240 * D^4 - 341820098768304 * D^5 - 1072628701248 * D^6) * B^3 ≥ (-723391947483693229232761545314106880 : ℤ) * B^3 := by gcongr
    have hsc_3 : (-1412874897429088338345237393191615000000000000000000 : ℤ) * B^10 ≤ (-723391947483693229232761545314106880 : ℤ) * B^3 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 3 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-723391947483693229232761545314106880 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (1953125000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_4 : (-44539911753333515188617886760 + 706630498642032291822083410 * D + 39135098013903071389654192 * D^2 - 57646592861794391 * D^3 + 3928025221294824 * D^4 + 58505439676816 * D^5 + 40562355200 * D^6) ≥ (-74276884083625749962566614760 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2, (hDpow 6).1, (hDpow 6).2]
    have hs_4 : (-44539911753333515188617886760 + 706630498642032291822083410 * D + 39135098013903071389654192 * D^2 - 57646592861794391 * D^3 + 3928025221294824 * D^4 + 58505439676816 * D^5 + 40562355200 * D^6) * B^4 ≥ (-74276884083625749962566614760 : ℤ) * B^4 := by gcongr
    have hsc_4 : (-18134004903228942861954739931640625000000000000000 : ℤ) * B^10 ≤ (-74276884083625749962566614760 : ℤ) * B^4 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 4 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-74276884083625749962566614760 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (244140625000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_5 : (-10696077358965380638219159716 - 311557103017206846020019512 * D - 3345080710336990481529152 * D^2 - 26520511954098216 * D^3 - 859576653104016 * D^4 - 4542375992192 * D^5) ≥ (-371950620233032200392169696234756 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_5 : (-10696077358965380638219159716 - 311557103017206846020019512 * D - 3345080710336990481529152 * D^2 - 26520511954098216 * D^3 - 859576653104016 * D^4 - 4542375992192 * D^5) * B^5 ≥ (-371950620233032200392169696234756 : ℤ) * B^5 := by gcongr
    have hsc_5 : (-11351032111603765881108694343101684570312500000000000000000 : ℤ) * B^10 ≤ (-371950620233032200392169696234756 : ℤ) * B^5 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 5 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-371950620233032200392169696234756 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (30517578125000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_6 : (408333300785273744833938848 + 66138579730612149641490868 * D - 208915898779620503 * D^2 + 3522325795273824 * D^3 + 116906365407440 * D^4 + 79675750400 * D^5) ≥ (-13437554175864702601161200 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2, (hDpow 5).1, (hDpow 5).2]
    have hs_6 : (408333300785273744833938848 + 66138579730612149641490868 * D - 208915898779620503 * D^2 + 3522325795273824 * D^3 + 116906365407440 * D^4 + 79675750400 * D^5) * B^6 ≥ (-13437554175864702601161200 : ℤ) * B^6 := by gcongr
    have hsc_6 : (-51260201171358881382603454589843750000000000000000000000 : ℤ) * B^10 ≤ (-13437554175864702601161200 : ℤ) * B^6 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 6 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-13437554175864702601161200 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (3814697265625000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_7 : (-25564999492897975058574464 - 5193647288840607403681156 * D + 12931375609164104 * D^2 - 222751338300248 * D^3 - 7034528099744 * D^4) ≥ (-70896166119536004618507269584 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_7 : (-25564999492897975058574464 - 5193647288840607403681156 * D + 12931375609164104 * D^2 - 222751338300248 * D^3 - 7034528099744 * D^4) * B^7 ≥ (-70896166119536004618507269584 : ℤ) * B^7 := by gcongr
    have hsc_7 : (-33805926379936220463994631568908691406250000000000000000000000000 : ℤ) * B^10 ≤ (-70896166119536004618507269584 : ℤ) * B^7 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 7 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-70896166119536004618507269584 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (476837158203125000000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_8 : (-750819164936048 - 151324652478576 * D - 47812102136 * D^2 + 3128464 * D^3 - 2448 * D^4) ≥ (-14417322786151169968 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2, (hDpow 4).1, (hDpow 4).2]
    have hs_8 : (-750819164936048 - 151324652478576 * D - 47812102136 * D^2 + 3128464 * D^3 - 2448 * D^4) * B^8 ≥ (-14417322786151169968 : ℤ) * B^8 := by gcongr
    have hsc_8 : (-859339403280685542106628417968750000000000000000000000000000 : ℤ) * B^10 ≤ (-14417322786151169968 : ℤ) * B^8 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 8 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-14417322786151169968 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (59604644775390625000000000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_9 : (-17661947045872 - 3682487246464 * D - 82107832 * D^2 - 78944 * D^3) ≥ (-75555649715011952 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_9 : (-17661947045872 - 3682487246464 * D - 82107832 * D^2 - 78944 * D^3) * B^9 ≥ (-75555649715011952 : ℤ) * B^9 := by gcongr
    have hsc_9 : (-562933457754641413688659667968750000000000000000000000000000000 : ℤ) * B^10 ≤ (-75555649715011952 : ℤ) * B^9 * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hbi := hB0pow 9 (by omega)
      norm_num at hbi
      have h1 := mul_le_mul_of_nonpos_left hbi (show (-75555649715011952 : ℤ) ≤ 0 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (7450580596923828125000000000000000000000000000 : ℤ) by norm_num)
      linarith only [h2]
    have hb_10 : (-192131182736 - 39563356064 * D + 2307520 * D^2 - 592 * D^3) ≥ (-622873214752016 : ℤ) := by linarith only [(hDpow 1).1, (hDpow 1).2, (hDpow 2).1, (hDpow 2).2, (hDpow 3).1, (hDpow 3).2]
    have hs_10 : (-192131182736 - 39563356064 * D + 2307520 * D^2 - 592 * D^3) * B^10 ≥ (-622873214752016 : ℤ) * B^10 := by gcongr
    have hsc_10 : (-580095886021867394447326660156250000000000000000000000000000000000 : ℤ) * B^10 ≤ (-622873214752016 : ℤ) * B^10 * (931322574615478515625000000000000000000000000000000 : ℤ) := by ring_nf; exact le_refl _
    have hsum1 : (-659777431954717 : ℤ) * B^10 * (931322574615478515625000000000000000000000000000000 : ℤ) ≤ ((0 : ℤ) * B^0 + (-296035554282921124376164427593922008000 : ℤ) * B^1 + (-71367594748812154114089060440480 : ℤ) * B^2 + (-723391947483693229232761545314106880 : ℤ) * B^3 + (-74276884083625749962566614760 : ℤ) * B^4 + (-371950620233032200392169696234756 : ℤ) * B^5 + (-13437554175864702601161200 : ℤ) * B^6 + (-70896166119536004618507269584 : ℤ) * B^7 + (-14417322786151169968 : ℤ) * B^8 + (-75555649715011952 : ℤ) * B^9 + (-622873214752016 : ℤ) * B^10) * (931322574615478515625000000000000000000000000000000 : ℤ) := by
      have hBp : (0 : ℤ) ≤ B^10 := by positivity
      linarith only [hBp, hsc_0, hsc_1, hsc_2, hsc_3, hsc_4, hsc_5, hsc_6, hsc_7, hsc_8, hsc_9, hsc_10]
    have hsum2 : ((166564308719732444177858726268369025 * D) * B^0 + (31656249597401831998081431840 * D - 390025382461145292850728220 * D^2 - 20328908997730119784309440 * D^3 - 69015216376419175040880 * D^4) * B^1 + (832820638272126199429008053131822661 - 8898702587133685051632052424 * D + 124871039785162597670893914 * D^2 + 5177455313011996979577852 * D^3 + 17242672320911232 * D^4 + 701080436970528 * D^5 + 4211598703104 * D^6 + 7149040704 * D^7) * B^2 + (158446207716845407111084610976 - 4090262445121377443957433824 * D - 163007808477592008267349656 * D^2 - 806546299471439977046332 * D^3 - 11838329749972240 * D^4 - 341820098768304 * D^5 - 1072628701248 * D^6) * B^3 + (-44539911753333515188617886760 + 706630498642032291822083410 * D + 39135098013903071389654192 * D^2 - 57646592861794391 * D^3 + 3928025221294824 * D^4 + 58505439676816 * D^5 + 40562355200 * D^6) * B^4 + (-10696077358965380638219159716 - 311557103017206846020019512 * D - 3345080710336990481529152 * D^2 - 26520511954098216 * D^3 - 859576653104016 * D^4 - 4542375992192 * D^5) * B^5 + (408333300785273744833938848 + 66138579730612149641490868 * D - 208915898779620503 * D^2 + 3522325795273824 * D^3 + 116906365407440 * D^4 + 79675750400 * D^5) * B^6 + (-25564999492897975058574464 - 5193647288840607403681156 * D + 12931375609164104 * D^2 - 222751338300248 * D^3 - 7034528099744 * D^4) * B^7 + (-750819164936048 - 151324652478576 * D - 47812102136 * D^2 + 3128464 * D^3 - 2448 * D^4) * B^8 + (-17661947045872 - 3682487246464 * D - 82107832 * D^2 - 78944 * D^3) * B^9 + (-192131182736 - 39563356064 * D + 2307520 * D^2 - 592 * D^3) * B^10) ≥ ((0 : ℤ) * B^0 + (-296035554282921124376164427593922008000 : ℤ) * B^1 + (-71367594748812154114089060440480 : ℤ) * B^2 + (-723391947483693229232761545314106880 : ℤ) * B^3 + (-74276884083625749962566614760 : ℤ) * B^4 + (-371950620233032200392169696234756 : ℤ) * B^5 + (-13437554175864702601161200 : ℤ) * B^6 + (-70896166119536004618507269584 : ℤ) * B^7 + (-14417322786151169968 : ℤ) * B^8 + (-75555649715011952 : ℤ) * B^9 + (-622873214752016 : ℤ) * B^10) := by linarith only [hs_0, hs_1, hs_2, hs_3, hs_4, hs_5, hs_6, hs_7, hs_8, hs_9, hs_10]
    linarith only [hsum1, hsum2]
  have hNtr_eq : (5 * B^2 + D) * (Glo B D)^2 - B^2 * (Aup B D)^2 = (166564308719732444177858726268369025 * D) * B^0 + (31656249597401831998081431840 * D - 390025382461145292850728220 * D^2 - 20328908997730119784309440 * D^3 - 69015216376419175040880 * D^4) * B^1 + (832820638272126199429008053131822661 - 8898702587133685051632052424 * D + 124871039785162597670893914 * D^2 + 5177455313011996979577852 * D^3 + 17242672320911232 * D^4 + 701080436970528 * D^5 + 4211598703104 * D^6 + 7149040704 * D^7) * B^2 + (158446207716845407111084610976 - 4090262445121377443957433824 * D - 163007808477592008267349656 * D^2 - 806546299471439977046332 * D^3 - 11838329749972240 * D^4 - 341820098768304 * D^5 - 1072628701248 * D^6) * B^3 + (-44539911753333515188617886760 + 706630498642032291822083410 * D + 39135098013903071389654192 * D^2 - 57646592861794391 * D^3 + 3928025221294824 * D^4 + 58505439676816 * D^5 + 40562355200 * D^6) * B^4 + (-10696077358965380638219159716 - 311557103017206846020019512 * D - 3345080710336990481529152 * D^2 - 26520511954098216 * D^3 - 859576653104016 * D^4 - 4542375992192 * D^5) * B^5 + (408333300785273744833938848 + 66138579730612149641490868 * D - 208915898779620503 * D^2 + 3522325795273824 * D^3 + 116906365407440 * D^4 + 79675750400 * D^5) * B^6 + (-25564999492897975058574464 - 5193647288840607403681156 * D + 12931375609164104 * D^2 - 222751338300248 * D^3 - 7034528099744 * D^4) * B^7 + (-750819164936048 - 151324652478576 * D - 47812102136 * D^2 + 3128464 * D^3 - 2448 * D^4) * B^8 + (-17661947045872 - 3682487246464 * D - 82107832 * D^2 - 78944 * D^3) * B^9 + (-192131182736 - 39563356064 * D + 2307520 * D^2 - 592 * D^3) * B^10 + (-582107520 - 116633824 * D - 8960 * D^2) * B^11 + (2534400 + 514560 * D - 64 * D^2) * B^12 := by unfold Glo Aup; ring
  have hNtr_top : 0 < (2534400 + 514560 * D - 64 * D^2) * B^12 + (-582107520 - 116633824 * D - 8960 * D^2) * B^11 + (-659777431954717 : ℤ) * B^10 := by
    have hfac : (2534400 + 514560 * D - 64 * D^2) * B^12 + (-582107520 - 116633824 * D - 8960 * D^2) * B^11 + (-659777431954717 : ℤ) * B^10 = ((2534400 + 514560 * D - 64 * D^2) * B^2 + (-582107520 - 116633824 * D - 8960 * D^2) * B + (-659777431954717 : ℤ)) * B^10 := by ring
    rw [hfac]
    have hin : 0 < (2534400 + 514560 * D - 64 * D^2) * B^2 + (-582107520 - 116633824 * D - 8960 * D^2) * B + (-659777431954717 : ℤ) := by
      have hDprod : 0 ≤ D * (8020 - D) := by nlinarith only [hDge, hDle]
      have hQ0 : 0 < (2534400 : ℤ) * B^2 + (-582107520 : ℤ) * B + (-659777431954717 : ℤ) := by nlinarith only [hB]
      have hQ1 : 0 < (12800000 : ℤ) * B^2 + (-1512296160000 : ℤ) * B + (-659777431954717 : ℤ) := by nlinarith
      have hdec : 8020 * ((2534400 + 514560 * D - 64 * D^2) * B^2 + (-582107520 - 116633824 * D - 8960 * D^2) * B + (-659777431954717 : ℤ)) =
          (8020 - D) * ((2534400 : ℤ) * B^2 + (-582107520 : ℤ) * B + (-659777431954717 : ℤ)) +
          D * ((12800000 : ℤ) * B^2 + (-1512296160000 : ℤ) * B + (-659777431954717 : ℤ)) +
          8020 * ((64 : ℤ) * B^2 + (8960 : ℤ) * B) * (D * (8020 - D)) := by ring
      have hc : 0 ≤ (64 * B^2 + 8960 * B) * (D * (8020 - D)) := by positivity
      nlinarith only [hDge, hDle, hQ0, hQ1, hdec, hc]
    positivity
  have hNtr_pos : B^2 * (Aup B D)^2 < (5 * B^2 + D) * (Glo B D)^2 := by linarith only [hNtr_eq, htail_Ntr, hNtr_top]
  have hsq1 : (gg0 B D)^2 ≤ (Aup B D * B^5)^2 := by nlinarith only [hmg0_pos, hmg0_ub]
  have hsq2 : (Glo B D * B^4)^2 ≤ (gg1 B D)^2 := by nlinarith only [hGlo_pos, hBpos, hmg1_lb, show 0 < Glo B D * B^4 by positivity]
  have hsq3 : (Aup B D * B^5)^2 < (5 * B^2 + D) * (Glo B D * B^4)^2 := by
    have h1 : (Aup B D * B^5)^2 = (B^2 * (Aup B D)^2) * B^8 := by ring
    have h2 : (5 * B^2 + D) * (Glo B D * B^4)^2 = ((5 * B^2 + D) * (Glo B D)^2) * B^8 := by ring
    rw [h1, h2]; gcongr
  have h5BD : 0 < 5 * B^2 + D := by positivity
  have hsq4 : (5 * B^2 + D) * (Glo B D * B^4)^2 ≤ (5 * B^2 + D) * (gg1 B D)^2 := by gcongr
  exact ⟨by linarith only [hmg0_pos], by linarith only [hmg1_pos], by linarith only [hsq1, hsq3, hsq4]⟩

private lemma cert_Qlo_large_m (m t : ℤ) (hm : 25000 ≤ m)
    (hAneg : 10 * t - 15 * m - 15 < 0)
    (hD0 : 0 ≤ (10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2)
    (hD1 : (10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2 ≤ 8020) :
    let j := t - 1
    let u := m - 2 * j + 1
    let q2n := (m - j + 1) * u^2 * (u + 2)^2 * (u + 4) - j * (m + 1) * u * (u + 2) * (u + 4) + j * (m + 1) * (u^2 + 6 * u * j + 8 * j)
    let qlon := q2n * u^4 - j * (m + 1) * (u^2 + 20 * j * u + 60 * j^2) * (u + 2)^2 * (u + 4)
    (m - t) * (m - t + 1) * u^7 * (u + 2)^2 * (u + 4) * 1000 <
      qlon * t * (t + 1) * 1000 - u^4 * (u + 2)^2 * (u + 4) * (m - t + 1) * (t + 1) := by
  intro j u q2n qlon
  set B : ℤ := 5 * m + 1
  set A : ℤ := 10 * t - 15 * m - 15
  set D : ℤ := A^2 - 5 * B^2
  have hscale : 1000000000 * (qlon * t * (t + 1) * 1000 - (m - t) * (m - t + 1) * u^7 * (u + 2)^2 * (u + 4) * 1000 - u^4 * (u + 2)^2 * (u + 4) * (m - t + 1) * (t + 1)) =
      128 * (gg0 B D + A * gg1 B D) := by
    have hAB := peq_Qlo_AB A B
    have h1 : 2 * B - 2 = 10 * m := by omega
    have h2 : A + 3 * B + 12 = 10 * t := by omega
    have h3 : -2 * A - 4 * B + 4 = 10 * u := by dsimp [u, j]; omega
    have h4 : A^2 - 5 * B^2 = D := rfl
    dsimp only at hAB; rw [h1, h2, h3, h4] at hAB
    rw [← hAB]; dsimp [qlon, q2n, j]; ring
  have ⟨hg0, hg1, hN⟩ := cert_Qlo_pos_BD B D (by omega) hD0 hD1
  have hA2 : 5 * B^2 + D = A^2 := by dsimp [D]; ring
  rw [hA2] at hN
  have hfac : (A * gg1 B D - gg0 B D) * (gg0 B D + A * gg1 B D) = A^2 * (gg1 B D)^2 - (gg0 B D)^2 := by ring
  have hdiff : 0 < A * gg1 B D - gg0 B D := by nlinarith
  have hpos : 0 < gg0 B D + A * gg1 B D := by nlinarith
  linarith




/-! ### Part A: Telescoping rational bounds for binomial prefix sums -/

private def S0 (m t : ℕ) : ℚ := ∑ j ∈ range t, (m.choose j : ℚ)

private def Q0 (m j : ℕ) : ℚ :=
  ((m : ℚ) - j + 1) / ((m : ℚ) - 2 * j + 1)

private def Q1 (m j : ℕ) : ℚ :=
  let u : ℚ := (m : ℚ) - 2 * j + 1
  Q0 m j - (j : ℚ) * (m + 1) / (u^2 * (u + 2))

private def Q2 (m j : ℕ) : ℚ :=
  let u : ℚ := (m : ℚ) - 2 * j + 1
  Q1 m j + (j : ℚ) * (m + 1) * (u^2 + 6 * u * j + 8 * j) / (u^3 * (u + 2)^2 * (u + 4))

private def Eterm (m j : ℕ) : ℚ :=
  let u : ℚ := (m : ℚ) - 2 * j + 1
  (j : ℚ) * (m + 1) * (u^2 + 20 * j * u + 60 * j^2) / u^7

private def Qlo (m j : ℕ) : ℚ := Q2 m j - Eterm m j

private lemma choose_pred_eq (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (m.choose (j - 1) : ℚ) = (m.choose j : ℚ) * (j : ℚ) / ((m : ℚ) - j + 1) := by
  have h := Nat.choose_succ_right_eq m (j - 1)
  have h1 : j - 1 + 1 = j := by omega
  have h2 : m - (j - 1) = m - j + 1 := by omega
  rw [h1, h2] at h
  have hq : (m.choose j : ℚ) * (j : ℚ) = (m.choose (j - 1) : ℚ) * ((m : ℚ) - j + 1) := by
    have := congrArg (Nat.cast (R := ℚ)) h
    push_cast at this
    have hsub : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := Nat.cast_sub hjm
    rw [hsub] at this
    linarith
  have hpos : (0 : ℚ) < (m : ℚ) - j + 1 := by
    have : (j : ℚ) ≤ (m : ℚ) := by exact_mod_cast hjm
    linarith
  field_simp [hpos.ne']
  linarith

private lemma step_Q0 (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    1 ≤ Q0 m j - Q0 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) := by
  set u : ℚ := (m : ℚ) - 2 * j + 1
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : 1 ≤ (m : ℚ) - j + 1 := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hjcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub hj1
  have hdiff : Q0 m j - Q0 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 =
      (j : ℚ) * ((m : ℚ) + 1) / (u * (u + 2) * ((m : ℚ) - j + 1)) := by
    unfold Q0
    rw [hjcast]
    have h1 : (m : ℚ) - 2 * j + 1 = u := rfl
    have h2 : (m : ℚ) - 2 * ((j : ℚ) - 1) + 1 = u + 2 := by dsimp [u]; ring
    rw [h1, h2]
    have hu0 : u ≠ 0 := by linarith
    have hu2 : u + 2 ≠ 0 := by linarith
    have hmj0 : (m : ℚ) - j + 1 ≠ 0 := by linarith
    field_simp [hu0, hu2, hmj0]
    dsimp [u]; ring
  have hpos : 0 ≤ (j : ℚ) * ((m : ℚ) + 1) / (u * (u + 2) * ((m : ℚ) - j + 1)) := by positivity
  linarith

private lemma diff_Q1 (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    let u : ℚ := (m : ℚ) - 2 * j + 1
    Q1 m j - Q1 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 =
      -((j : ℚ) * ((m : ℚ) + 1) * (u^2 + 6 * u * j + 8 * j)) /
        (u^2 * (u + 2)^2 * (u + 4) * ((m : ℚ) - j + 1)) := by
  intro u
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : 1 ≤ (m : ℚ) - j + 1 := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hjcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub hj1
  unfold Q1 Q0; dsimp only
  rw [hjcast]
  have h1 : (m : ℚ) - 2 * j + 1 = u := rfl
  have h2 : (m : ℚ) - 2 * ((j : ℚ) - 1) + 1 = u + 2 := by dsimp [u]; ring
  have h3 : (m : ℚ) - 2 * ((j : ℚ) - 1) + 1 + 2 = u + 4 := by dsimp [u]; ring
  rw [h1, h2]
  have hu0 : u ≠ 0 := by linarith
  have hu2 : u + 2 ≠ 0 := by linarith
  have hu4 : u + 4 ≠ 0 := by linarith
  have hmj0 : (m : ℚ) - j + 1 ≠ 0 := by linarith
  have h24 : u + 2 + 2 = u + 4 := by ring
  rw [h24]
  field_simp [hu0, hu2, hu4, hmj0]
  dsimp [u]; ring

private lemma step_Q1 (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    Q1 m j - Q1 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) ≤ 1 := by
  have hd := diff_Q1 m j hj1 h2j
  dsimp only at hd
  set u : ℚ := (m : ℚ) - 2 * j + 1
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : 1 ≤ (m : ℚ) - j + 1 := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hnonneg : 0 ≤ (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 6 * u * j + 8 * j) /
      (u^2 * (u + 2)^2 * (u + 4) * ((m : ℚ) - j + 1)) := by positivity
  rw [neg_div] at hd
  linarith

private lemma diff_Q2 (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    let u : ℚ := (m : ℚ) - 2 * j + 1
    Q2 m j - Q2 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 =
      (j : ℚ) * ((m : ℚ) + 1) *
        ((u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
          (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384)) /
        (u^3 * (u + 2)^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) := by
  intro u
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : 1 ≤ (m : ℚ) - j + 1 := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hjcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub hj1
  have hQ1 := diff_Q1 m j hj1 h2j
  dsimp only at hQ1
  have hsplit : Q2 m j - Q2 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 =
      (Q1 m j - Q1 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1) +
      ((j : ℚ) * ((m : ℚ) + 1) * (u^2 + 6 * u * j + 8 * j) / (u^3 * (u + 2)^2 * (u + 4)) -
       ((j : ℚ) - 1) * ((m : ℚ) + 1) * ((u + 2)^2 + 6 * (u + 2) * ((j : ℚ) - 1) + 8 * ((j : ℚ) - 1)) /
         ((u + 2)^3 * (u + 4)^2 * (u + 6)) * (j : ℚ) / ((m : ℚ) - j + 1)) := by
    unfold Q2; dsimp only
    rw [hjcast]
    have h1 : (m : ℚ) - 2 * j + 1 = u := rfl
    have h2 : (m : ℚ) - 2 * ((j : ℚ) - 1) + 1 = u + 2 := by dsimp [u]; ring
    have h22 : u + 2 + 2 = u + 4 := by ring
    have h24 : u + 2 + 4 = u + 6 := by ring
    rw [h1, h2, h22, h24]
    ring
  have hQ1' : Q1 m j - Q1 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 = -((j : ℚ) * ((m : ℚ) + 1) * (u^2 + 6 * u * j + 8 * j)) / (u^2 * (u + 2)^2 * (u + 4) * ((m : ℚ) - j + 1)) := hQ1
  rw [hsplit, hQ1']
  have hu0 : u ≠ 0 := by linarith
  have hu2 : u + 2 ≠ 0 := by linarith
  have hu4 : u + 4 ≠ 0 := by linarith
  have hu6 : u + 6 ≠ 0 := by linarith
  have hmj0 : (m : ℚ) - j + 1 ≠ 0 := by linarith
  field_simp [hu0, hu2, hu4, hu6, hmj0]
  dsimp [u]; ring

private lemma step_Q2 (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    1 ≤ Q2 m j - Q2 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) := by
  have hd := diff_Q2 m j hj1 h2j
  dsimp only at hd
  set u : ℚ := (m : ℚ) - 2 * j + 1
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : 1 ≤ (m : ℚ) - j + 1 := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hjq : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
  have hnum : 0 ≤ (u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
      (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384) := by
    have hrew : (u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
        (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384) =
        u^5 + (20 * (j : ℚ) - 2) * u^4 + (80 * (j : ℚ) - 16) * u^3 + 48 * (j : ℚ) * u^2 +
        (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384) := by ring
    rw [hrew]
    have h1 : 0 ≤ 20 * (j : ℚ) - 2 := by linarith
    have h2 : 0 ≤ 80 * (j : ℚ) - 16 := by linarith
    positivity
  have hnonneg : 0 ≤ (j : ℚ) * ((m : ℚ) + 1) *
      ((u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
        (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384)) /
      (u^3 * (u + 2)^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) := by positivity
  linarith

private lemma step_Qlo (m j : ℕ) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ m) :
    Qlo m j - Qlo m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) ≤ 1 := by
  set u : ℚ := (m : ℚ) - 2 * j + 1
  have hu : 1 ≤ u := by
    have : (2 * j : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2j
    dsimp [u]; linarith
  have hmj : (m : ℚ) - j + 1 = u + (j : ℚ) := by dsimp [u]; ring
  have hmj_pos : (0 : ℚ) < (m : ℚ) - j + 1 := by linarith [show (0 : ℚ) ≤ (j : ℚ) by positivity]
  have hjcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub hj1
  have hE_mono : Eterm m (j - 1) ≤ Eterm m j := by
    unfold Eterm; dsimp only
    rw [hjcast]
    have h1 : (m : ℚ) - 2 * j + 1 = u := rfl
    have h2 : (m : ℚ) - 2 * ((j : ℚ) - 1) + 1 = u + 2 := by dsimp [u]; ring
    rw [h1, h2]
    have hrew1 : ((j : ℚ) - 1) * ((m : ℚ) + 1) * ((u + 2)^2 + 20 * ((j : ℚ) - 1) * (u + 2) + 60 * ((j : ℚ) - 1)^2) / (u + 2)^7 =
        ((m : ℚ) + 1) * (((j : ℚ) - 1) / (u + 2)^5 + 20 * ((j : ℚ) - 1)^2 / (u + 2)^6 + 60 * ((j : ℚ) - 1)^3 / (u + 2)^7) := by
      have : u + 2 ≠ 0 := by linarith
      field_simp [this]
    have hrew2 : (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) / u^7 =
        ((m : ℚ) + 1) * ((j : ℚ) / u^5 + 20 * (j : ℚ)^2 / u^6 + 60 * (j : ℚ)^3 / u^7) := by
      have : u ≠ 0 := by linarith
      field_simp [this]
    rw [hrew1, hrew2]
    have hj_nn : 0 ≤ (j : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
      linarith
    have hj_le : (j : ℚ) - 1 ≤ (j : ℚ) := by linarith
    have hu_le : u ≤ u + 2 := by linarith
    have hm1 : 0 ≤ (m : ℚ) + 1 := by positivity
    have t1 : ((j : ℚ) - 1) / (u + 2)^5 ≤ (j : ℚ) / u^5 :=
      div_le_div₀ (by positivity) hj_le (by positivity) (by gcongr)
    have t2 : 20 * ((j : ℚ) - 1)^2 / (u + 2)^6 ≤ 20 * (j : ℚ)^2 / u^6 :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    have t3 : 60 * ((j : ℚ) - 1)^3 / (u + 2)^7 ≤ 60 * (j : ℚ)^3 / u^7 :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    nlinarith
  have hDE_lb : Eterm m j * u / ((m : ℚ) - j + 1) ≤
      Eterm m j - Eterm m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) := by
    have h1 : Eterm m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) ≤
        Eterm m j * (j : ℚ) / ((m : ℚ) - j + 1) := by gcongr
    have h2 : Eterm m j - Eterm m j * (j : ℚ) / ((m : ℚ) - j + 1) =
        Eterm m j * u / ((m : ℚ) - j + 1) := by
      field_simp [hmj_pos.ne']
      rw [hmj]; ring
    linarith
  have hN2_ub : (u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
      (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384) ≤
      (u + 2)^3 * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) := by
    have hdiff : (u + 2)^3 * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) -
        ((u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
         (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384)) =
        8 * u^4 + 28 * u^3 + 8 * u^2 +
        (j : ℚ) * (40 * u^3 + 192 * u^2 + 160 * u) +
        (j : ℚ)^2 * (80 * u + 96) := by ring
    have : 0 ≤ 8 * u^4 + 28 * u^3 + 8 * u^2 +
        (j : ℚ) * (40 * u^3 + 192 * u^2 + 160 * u) +
        (j : ℚ)^2 * (80 * u + 96) := by positivity
    linarith
  have hQ2 := diff_Q2 m j hj1 h2j
  dsimp only at hQ2
  have hQ2_ub : Q2 m j - Q2 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 ≤
      Eterm m j * u / ((m : ℚ) - j + 1) := by
    rw [hQ2]
    have h1 : (j : ℚ) * ((m : ℚ) + 1) *
        ((u^5 - 2 * u^4 - 16 * u^3) + (j : ℚ) * (20 * u^4 + 80 * u^3 + 48 * u^2) +
          (j : ℚ)^2 * (60 * u^3 + 360 * u^2 + 640 * u + 384)) /
        (u^3 * (u + 2)^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) ≤
        (j : ℚ) * ((m : ℚ) + 1) * ((u + 2)^3 * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2)) /
        (u^3 * (u + 2)^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) := by
      gcongr
    have hcancel : (j : ℚ) * ((m : ℚ) + 1) * ((u + 2)^3 * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2)) /
        (u^3 * (u + 2)^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) =
        (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) /
        (u^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) := by
      have hu2 : (u + 2)^3 ≠ 0 := by positivity
      field_simp [hu2]
    have hden : u^6 * ((m : ℚ) - j + 1) ≤ u^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1) := by
      have : u^3 ≤ (u + 4)^2 * (u + 6) := by nlinarith
      have : u^6 = u^3 * u^3 := by ring
      nlinarith [mul_le_mul_of_nonneg_left ‹u^3 ≤ (u + 4)^2 * (u + 6)› (show 0 ≤ u^3 * ((m : ℚ) - j + 1) by positivity)]
    have h2 : (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) /
        (u^3 * (u + 4)^2 * (u + 6) * ((m : ℚ) - j + 1)) ≤
        (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) /
        (u^6 * ((m : ℚ) - j + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hEeq : Eterm m j * u / ((m : ℚ) - j + 1) =
        (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) /
        (u^6 * ((m : ℚ) - j + 1)) := by
      unfold Eterm; dsimp only
      have hu0 : u ≠ 0 := by linarith
      change (j : ℚ) * ((m : ℚ) + 1) * (u^2 + 20 * (j : ℚ) * u + 60 * (j : ℚ)^2) / u^7 * u / ((m : ℚ) - j + 1) = _
      field_simp [hu0, hmj_pos.ne']
    linarith
  have hQlo_split : Qlo m j - Qlo m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1 =
      (Q2 m j - Q2 m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) - 1) -
      (Eterm m j - Eterm m (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1)) := by
    unfold Qlo; ring
  linarith

private lemma S0_ge_of_step (Q : ℕ → ℚ) (m t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ m)
    (h0 : Q 0 = 1)
    (hstep : ∀ j, 1 ≤ j → j < t → Q j - Q (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1) ≤ 1) :
    Q (t - 1) * (m.choose (t - 1) : ℚ) ≤ S0 m t := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [S0, h0]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hkm : k' + 1 ≤ m := by omega
      have ih' := ih hk1 hkm (fun j hj1 hjk => hstep j hj1 (by omega))
      have hS : S0 m (k' + 2) = S0 m (k' + 1) + (m.choose (k' + 1) : ℚ) := by
        unfold S0; rw [Finset.sum_range_succ]
      have hch := choose_pred_eq m (k' + 1) hk1 hkm
      have hs := hstep (k' + 1) hk1 (by omega)
      simp only [Nat.add_sub_cancel] at ih' hch hs
      have hpos : (0 : ℚ) ≤ (m.choose (k' + 1) : ℚ) := by positivity
      have hmul : Q (k' + 1) * (m.choose (k' + 1) : ℚ) ≤
          (Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1) * (m.choose (k' + 1) : ℚ) := by
        have : Q (k' + 1) ≤ Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right this hpos
      have hrew : (Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1) * (m.choose (k' + 1) : ℚ) =
          Q k' * ((m.choose (k' + 1) : ℚ) * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1)) + (m.choose (k' + 1) : ℚ) := by ring
      rw [hrew, ← hch] at hmul
      simp only [Nat.add_sub_cancel]
      linarith

private lemma S0_le_of_step (Q : ℕ → ℚ) (m t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ m)
    (h0 : Q 0 = 1)
    (hstep : ∀ j, 1 ≤ j → j < t → 1 ≤ Q j - Q (j - 1) * (j : ℚ) / ((m : ℚ) - j + 1)) :
    S0 m t ≤ Q (t - 1) * (m.choose (t - 1) : ℚ) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [S0, h0]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hkm : k' + 1 ≤ m := by omega
      have ih' := ih hk1 hkm (fun j hj1 hjk => hstep j hj1 (by omega))
      have hS : S0 m (k' + 2) = S0 m (k' + 1) + (m.choose (k' + 1) : ℚ) := by
        unfold S0; rw [Finset.sum_range_succ]
      have hch := choose_pred_eq m (k' + 1) hk1 hkm
      have hs := hstep (k' + 1) hk1 (by omega)
      simp only [Nat.add_sub_cancel] at ih' hch hs
      have hpos : (0 : ℚ) ≤ (m.choose (k' + 1) : ℚ) := by positivity
      have hmul : (Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1) * (m.choose (k' + 1) : ℚ) ≤
          Q (k' + 1) * (m.choose (k' + 1) : ℚ) := by
        have : Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1 ≤ Q (k' + 1) := by linarith
        exact mul_le_mul_of_nonneg_right this hpos
      have hrew : (Q k' * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1) + 1) * (m.choose (k' + 1) : ℚ) =
          Q k' * ((m.choose (k' + 1) : ℚ) * ((k' + 1 : ℕ) : ℚ) / ((m : ℚ) - (k' + 1 : ℕ) + 1)) + (m.choose (k' + 1) : ℚ) := by ring
      rw [hrew, ← hch] at hmul
      simp only [Nat.add_sub_cancel]
      linarith

private lemma S0_bounds (m t : ℕ) (ht1 : 1 ≤ t) (h2t : 2 * t ≤ m + 1) :
    Q1 m (t - 1) * (m.choose (t - 1) : ℚ) ≤ S0 m t ∧
    Qlo m (t - 1) * (m.choose (t - 1) : ℚ) ≤ S0 m t ∧
    S0 m t ≤ Q2 m (t - 1) * (m.choose (t - 1) : ℚ) ∧
    S0 m t ≤ Q0 m (t - 1) * (m.choose (t - 1) : ℚ) := by
  have hQ0_0 : Q0 m 0 = 1 := by
    unfold Q0; simp; positivity
  have hQ1_0 : Q1 m 0 = 1 := by unfold Q1; simp [hQ0_0]
  have hQ2_0 : Q2 m 0 = 1 := by unfold Q2; simp [hQ1_0]
  have hQlo_0 : Qlo m 0 = 1 := by unfold Qlo Eterm; simp [hQ2_0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact S0_ge_of_step (Q1 m) m t ht1 (by omega) hQ1_0 (fun j hj1 hjt => step_Q1 m j hj1 (by omega))
  · exact S0_ge_of_step (Qlo m) m t ht1 (by omega) hQlo_0 (fun j hj1 hjt => step_Qlo m j hj1 (by omega))
  · exact S0_le_of_step (Q2 m) m t ht1 (by omega) hQ2_0 (fun j hj1 hjt => step_Q2 m j hj1 (by omega))
  · exact S0_le_of_step (Q0 m) m t ht1 (by omega) hQ0_0 (fun j hj1 hjt => step_Q0 m j hj1 (by omega))

/-! ### Part B: Partial ratio sums to kill the 6 concrete survivors -/

private def rsum (m t : ℕ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | K + 1 =>
    let (s, r) := rsum m t K
    let r' := r * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ)
    (s + r', r')

private lemma rsum_spec (m t K : ℕ) (hKt : K ≤ t) (htm : t ≤ m) :
    (rsum m t K).2 * (m.choose t : ℚ) = (m.choose (t - K) : ℚ) ∧
    S0 m t = (rsum m t K).1 * (m.choose t : ℚ) + S0 m (t - K) := by
  induction K with
  | zero => simp [rsum]
  | succ k ih =>
    obtain ⟨hr, hs⟩ := ih (by omega)
    have hch := choose_pred_eq m (t - k) (by omega) (by omega)
    have hsub : t - k - 1 = t - (k + 1) := by omega
    rw [hsub] at hch
    have hden : ((m : ℚ) - ((t - k : ℕ) : ℚ) + 1) = ((m - t + k + 1 : ℕ) : ℚ) := by
      have : t - k ≤ m := by omega
      have h1 : ((t - k : ℕ) : ℚ) = (t : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
      have h2 : ((m - t : ℕ) : ℚ) = (m : ℚ) - (t : ℚ) := Nat.cast_sub htm
      push_cast; rw [h1, h2]; ring
    rw [hden] at hch
    have hnext : (rsum m t (k + 1)).2 * (m.choose t : ℚ) = (m.choose (t - (k + 1)) : ℚ) := by
      simp only [rsum]
      calc (rsum m t k).2 * ((t - k : ℕ) : ℚ) / ((m - t + k + 1 : ℕ) : ℚ) * (m.choose t : ℚ)
          = ((rsum m t k).2 * (m.choose t : ℚ)) * ((t - k : ℕ) : ℚ) / ((m - t + k + 1 : ℕ) : ℚ) := by ring
        _ = (m.choose (t - k) : ℚ) * ((t - k : ℕ) : ℚ) / ((m - t + k + 1 : ℕ) : ℚ) := by rw [hr]
        _ = (m.choose (t - (k + 1)) : ℚ) := hch.symm
    refine ⟨hnext, ?_⟩
    have hSsplit : S0 m (t - k) = S0 m (t - (k + 1)) + (m.choose (t - (k + 1)) : ℚ) := by
      have : t - k = (t - (k + 1)) + 1 := by omega
      unfold S0; rw [this, Finset.sum_range_succ]
    rw [hs, hSsplit, ← hnext]
    simp only [rsum]
    ring

private lemma kill_survivor_pos (m t K : ℕ) (hKt : K ≤ t) (htm : t < m)
    (hupper : S0 m t ≤ (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3))
    (hcheck : ((m - t : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ) + 1 / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) < (rsum m t K).1) :
    False := by
  obtain ⟨_, hs⟩ := rsum_spec m t K hKt htm.le
  have hS0_nn : 0 ≤ S0 m (t - K) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hct_pos : (0 : ℚ) < (m.choose t : ℚ) := by exact_mod_cast Nat.choose_pos htm.le
  have hch1 : (m.choose (t + 1) : ℚ) = (m.choose t : ℚ) * ((m - t : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ) := by
    have h := Nat.choose_succ_right_eq m t
    have hq := congrArg (Nat.cast (R := ℚ)) h
    push_cast at hq ⊢
    have hp : ((t : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hp]
    linarith
  have h1 : (rsum m t K).1 * (m.choose t : ℚ) ≤ S0 m t := by linarith
  have h2 : (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) =
      (((m - t : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ) + 1 / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3)) * (m.choose t : ℚ) := by
    rw [hch1]; ring
  nlinarith

private lemma kill_survivor_neg (m t K : ℕ) (hKt : K < t) (h2t : 2 * t ≤ m + 1)
    (hlower : (m.choose (t + 1) : ℚ) ≤ S0 m t)
    (hcheck : (rsum m t K).1 + (rsum m t K).2 * Q0 m (t - K - 1) * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ) <
      ((m - t : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ)) :
    False := by
  obtain ⟨hr, hs⟩ := rsum_spec m t K hKt.le (by omega)
  have hQ0 := (S0_bounds m (t - K) (by omega) (by omega)).2.2.2
  have hch := choose_pred_eq m (t - K) (by omega) (by omega)
  have hden : ((m : ℚ) - ((t - K : ℕ) : ℚ) + 1) = ((m - t + K + 1 : ℕ) : ℚ) := by
    have h1 : ((t - K : ℕ) : ℚ) = (t : ℚ) - (K : ℚ) := Nat.cast_sub hKt.le
    have h2 : ((m - t : ℕ) : ℚ) = (m : ℚ) - (t : ℚ) := Nat.cast_sub (by omega)
    push_cast; rw [h1, h2]; ring
  rw [hden] at hch
  have htail : S0 m (t - K) ≤ ((rsum m t K).2 * Q0 m (t - K - 1) * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ)) * (m.choose t : ℚ) := by
    calc S0 m (t - K) ≤ Q0 m (t - K - 1) * (m.choose (t - K - 1) : ℚ) := hQ0
      _ = Q0 m (t - K - 1) * ((m.choose (t - K) : ℚ) * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ)) := by rw [hch]
      _ = Q0 m (t - K - 1) * (((rsum m t K).2 * (m.choose t : ℚ)) * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ)) := by rw [← hr]
      _ = ((rsum m t K).2 * Q0 m (t - K - 1) * ((t - K : ℕ) : ℚ) / ((m - t + K + 1 : ℕ) : ℚ)) * (m.choose t : ℚ) := by ring
  have hct_pos : (0 : ℚ) < (m.choose t : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ m)
  have hch1 : (m.choose (t + 1) : ℚ) = (((m - t : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ)) * (m.choose t : ℚ) := by
    have h := Nat.choose_succ_right_eq m t
    have hq := congrArg (Nat.cast (R := ℚ)) h
    push_cast at hq ⊢
    have hp : ((t : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hp]
    linarith
  nlinarith

private lemma kill_all_six (m t : ℕ)
    (hcases : (m = 332 ∧ t = 128) ∨ (m = 455 ∧ t = 175) ∨ (m = 1489 ∧ t = 570) ∨
      (m = 2887 ∧ t = 1104) ∨ (m = 3730 ∧ t = 1426) ∨ (m = 8000 ∧ t = 3057))
    (hlower : (m.choose (t + 1) : ℚ) ≤ S0 m t)
    (hupper : S0 m t ≤ (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3)) :
    False := by
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact kill_survivor_pos 332 128 17 (by omega) (by omega) hupper (by simp only [rsum]; norm_num)
  · exact kill_survivor_neg 455 175 11 (by omega) (by omega) hlower (by simp only [rsum, Q0]; norm_num)
  · exact kill_survivor_neg 1489 570 15 (by omega) (by omega) hlower (by simp only [rsum, Q0]; norm_num)
  · exact kill_survivor_neg 2887 1104 19 (by omega) (by omega) hlower (by simp only [rsum, Q0]; norm_num)
  · exact kill_survivor_neg 3730 1426 18 (by omega) (by omega) hlower (by simp only [rsum, Q0]; norm_num)
  · exact kill_survivor_neg 8000 3057 22 (by omega) (by omega) hlower (by simp only [rsum, Q0]; norm_num)

/-! ### Part C: Geometric decay for the upper-rows error term -/

private lemma choose_ratio_step (m j : ℕ) (h5j : 5 * (j + 1) ≤ 2 * m) :
    3 * m.choose j ≤ 2 * m.choose (j + 1) := by
  refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (by omega)
  have h := Nat.choose_succ_right_eq m j
  calc 3 * m.choose j * (j + 1) = m.choose j * (3 * (j + 1)) := by ring
    _ ≤ m.choose j * (2 * (m - j)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (m.choose j * (m - j)) := by ring
    _ = 2 * (m.choose (j + 1) * (j + 1)) := by rw [← h]
    _ = 2 * m.choose (j + 1) * (j + 1) := by ring

private lemma choose_pow_decay (m a k : ℕ) (h5 : 5 * (a + k) ≤ 2 * m) :
    3^k * m.choose a ≤ 2^k * m.choose (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := choose_ratio_step m (a + k) (by omega)
    have ih' := ih (by omega)
    calc 3^(k + 1) * m.choose a = 3 * (3^k * m.choose a) := by ring
      _ ≤ 3 * (2^k * m.choose (a + k)) := Nat.mul_le_mul_left 3 ih'
      _ = 2^k * (3 * m.choose (a + k)) := by ring
      _ ≤ 2^k * (2 * m.choose (a + k + 1)) := Nat.mul_le_mul_left (2^k) hstep
      _ = 2^(k + 1) * m.choose (a + (k + 1)) := by ring

private lemma exp_beats_poly (m : ℕ) (hm : 300 ≤ m) :
    4000 * m^3 * 2^(m / 5 - 5) ≤ 27 * 3^(m / 5 - 5) := by
  have hbase : ∀ r < 5, 4000 * (300 + r)^3 * 2^((300 + r) / 5 - 5) ≤ 27 * 3^((300 + r) / 5 - 5) := by
    decide
  have hind : ∀ q : ℕ, ∀ r < 5,
      4000 * (300 + 5 * q + r)^3 * 2^((300 + 5 * q + r) / 5 - 5) ≤
        27 * 3^((300 + 5 * q + r) / 5 - 5) := by
    intro q
    induction q with
    | zero => intro r hr; simpa using hbase r hr
    | succ q ih =>
      intro r hr
      have ih' := ih r hr
      set x := 300 + 5 * q + r
      have hx : 300 ≤ x := by omega
      have hk : (300 + 5 * (q + 1) + r) / 5 - 5 = (x / 5 - 5) + 1 := by omega
      rw [hk, show 300 + 5 * (q + 1) + r = x + 5 by omega, pow_succ, pow_succ]
      have hcub : 2 * (x + 5)^3 ≤ 3 * x^3 := by
        zify
        have hx2 : (90000 : ℤ) ≤ (x : ℤ)^2 := by nlinarith
        nlinarith
      calc 4000 * (x + 5)^3 * (2^(x / 5 - 5) * 2)
          = 4000 * (2 * (x + 5)^3) * 2^(x / 5 - 5) := by ring
        _ ≤ 4000 * (3 * x^3) * 2^(x / 5 - 5) := by gcongr
        _ = 3 * (4000 * x^3 * 2^(x / 5 - 5)) := by ring
        _ ≤ 3 * (27 * 3^(x / 5 - 5)) := Nat.mul_le_mul_left 3 ih'
        _ = 27 * (3^(x / 5 - 5) * 3) := by ring
  have hq := hind ((m - 300) / 5) ((m - 300) % 5) (Nat.mod_lt _ (by omega))
  have hm_eq : 300 + 5 * ((m - 300) / 5) + (m - 300) % 5 = m := by omega
  rwa [hm_eq] at hq

private lemma choose_mono_half (m a b : ℕ) (hab : a ≤ b) (hb : 2 * b ≤ m) :
    m.choose a ≤ m.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hstep : m.choose (a + d) ≤ m.choose (a + d + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := a + d + 1) ?_ (by omega)
      have h := Nat.choose_succ_right_eq m (a + d)
      have : a + d + 1 ≤ m - (a + d) := by omega
      calc m.choose (a + d) * (a + d + 1) ≤ m.choose (a + d) * (m - (a + d)) := Nat.mul_le_mul_left _ this
        _ = m.choose (a + d + 1) * (a + d + 1) := h.symm
    exact le_trans ih' hstep

private lemma err_bound (m t jmax : ℕ) (hm : 300 ≤ m) (ht_hi : 5 * t ≤ 2 * m)
    (ht_lo : 37 * m ≤ 100 * t) (hj_gap : jmax + (m / 5 - 5) ≤ t) :
    ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) * (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) ≤
      (m.choose t : ℚ) := by
  have h5j : 5 * jmax ≤ 2 * m := by omega
  have hsum_le : (∑ j ∈ Ioc 0 jmax, m.choose j : ℚ) ≤ 3 * (m.choose jmax : ℚ) := by
    cases jmax with
    | zero => simp
    | succ jm =>
      have hS := (S0_bounds m (jm + 2) (by omega) (by omega)).2.2.2
      have heq : (∑ j ∈ Ioc 0 (jm + 1), (m.choose j : ℚ)) + 1 = S0 m (jm + 2) := by
        unfold S0
        have hset : range (jm + 2) = insert 0 (Ioc 0 (jm + 1)) := by
          ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega
        rw [hset, sum_insert (by simp), Nat.choose_zero_right]; push_cast; ring
      have hQ0_le : Q0 m (jm + 1) ≤ 3 := by
        unfold Q0
        have h5q : (5 * ((jm + 1 : ℕ) : ℚ)) ≤ 2 * (m : ℚ) := by exact_mod_cast h5j
        have hu : (0 : ℚ) < (m : ℚ) - 2 * ((jm + 1 : ℕ) : ℚ) + 1 := by linarith
        rw [div_le_iff₀ hu]
        linarith
      have hch_nn : (0 : ℚ) ≤ (m.choose (jm + 1) : ℚ) := by positivity
      have : Q0 m (jm + 1) * (m.choose (jm + 1) : ℚ) ≤ 3 * (m.choose (jm + 1) : ℚ) :=
        mul_le_mul_of_nonneg_right hQ0_le hch_nn
      change S0 m (jm + 2) ≤ Q0 m (jm + 1) * (m.choose (jm + 1) : ℚ) at hS
      linarith
  have hm_le_ch : (m : ℚ) ≤ (m.choose (max 1 jmax) : ℚ) := by
    have h1 : 1 ≤ max 1 jmax := le_max_left _ _
    have h2 : max 1 jmax ≤ m - 1 := by omega
    have hmono : m.choose 1 ≤ m.choose (max 1 jmax) := by
      have hhalf : max 1 jmax ≤ m / 2 := by omega
      exact choose_mono_half m 1 (max 1 jmax) h1 (by omega)
    rw [Nat.choose_one_right] at hmono
    exact_mod_cast hmono
  have hch_j_le : (m.choose jmax : ℚ) ≤ (m.choose (max 1 jmax) : ℚ) := by
    by_cases hj0 : jmax = 0
    · subst hj0; simp; exact_mod_cast (by omega : 1 ≤ m)
    · have : max 1 jmax = jmax := by omega
      rw [this]
  have htot : ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) ≤ 4 * (m.choose (max 1 jmax) : ℚ) := by
    push_cast
    linarith
  have hdecay : 3^(m / 5 - 5) * m.choose (max 1 jmax) ≤ 2^(m / 5 - 5) * m.choose t := by
    have hgap1 : max 1 jmax + (m / 5 - 5) ≤ t := by omega
    have hdec := choose_pow_decay m (max 1 jmax) (m / 5 - 5) (by omega)
    have hmono : m.choose (max 1 jmax + (m / 5 - 5)) ≤ m.choose t :=
      choose_mono_half m (max 1 jmax + (m / 5 - 5)) t hgap1 (by omega)
    exact le_trans hdec (Nat.mul_le_mul_left _ hmono)
  have hu_le : 3 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1) ≤ (m : ℚ) := by
    have ht1 : 1 ≤ t := by omega
    rw [Nat.cast_sub ht1]; push_cast
    have h1 : (37 * (m : ℚ)) ≤ 100 * (t : ℚ) := by exact_mod_cast ht_lo
    have h2 : (300 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hu_nn : (0 : ℚ) ≤ (m : ℚ) - 2 * (t - 1 : ℕ) + 1 := by
    have : 2 * (t - 1) ≤ m := by omega
    have : (2 * (t - 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast this
    linarith
  have hu3 : 27 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3 ≤ (m : ℚ)^3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ 3 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)) hu_le 3
    linarith [show (3 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1))^3 = 27 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3 by ring]
  have hexp : (4000 : ℚ) * (m : ℚ)^3 * 2^(m / 5 - 5) ≤ 27 * 3^(m / 5 - 5) := by
    exact_mod_cast exp_beats_poly m hm
  have hdec_q : (3 : ℚ)^(m / 5 - 5) * (m.choose (max 1 jmax) : ℚ) ≤
      (2 : ℚ)^(m / 5 - 5) * (m.choose t : ℚ) := by exact_mod_cast hdecay
  have hstep1 : ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) * (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) * (27 * 2^(m / 5 - 5)) ≤
      (4000 * (m : ℚ)^3 * 2^(m / 5 - 5)) * (m.choose (max 1 jmax) : ℚ) := by
    have h1 : ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) * (1000 * (27 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3)) ≤
        (4 * (m.choose (max 1 jmax) : ℚ)) * (1000 * (m : ℚ)^3) :=
      mul_le_mul htot (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ 2^(m / 5 - 5))
    linarith
  have hstep2 : (4000 * (m : ℚ)^3 * 2^(m / 5 - 5)) * (m.choose (max 1 jmax) : ℚ) ≤
      (27 * 3^(m / 5 - 5)) * (m.choose (max 1 jmax) : ℚ) :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  have hstep3 : (27 * 3^(m / 5 - 5)) * (m.choose (max 1 jmax) : ℚ) ≤
      (m.choose t : ℚ) * (27 * 2^(m / 5 - 5)) := by linarith
  have hpos27 : (0 : ℚ) < 27 * 2^(m / 5 - 5) := by positivity
  nlinarith


/-! ### Part D: Pascal triangle cut geometry for n*b < 5*a -/

private def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u * (p.1 : ℤ) + v * p.2 ≤ d), Nat.choose p.1 p.2

private def total (n : ℕ) : ℕ := 2^(n + 1) - 2 * (n + 1)

private def rowSum (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r - 1), if u * (r : ℤ) + v * k ≤ d then Nat.choose r k else 0

private def rowPrefix (r k : ℕ) : ℕ := ∑ x ∈ Ioc 0 k, r.choose x

private def wt (p : ℕ × ℕ) : ℕ := p.1.choose p.2

private def weightOf (s : Finset (ℕ × ℕ)) : ℕ := ∑ p ∈ s, wt p

private def tailCols (t J : ℕ) : Finset (ℕ × ℕ) := (entries t).filter (fun p => J ≤ p.2)

private def upper (t : ℕ) (a b d : ℤ) : Finset (ℕ × ℕ) :=
  (entries t).filter (fun p => d < a * (p.1 : ℤ) + b * p.2)

private lemma entry_iff {t : ℕ} {p : ℕ × ℕ} :
    p ∈ entries t ↔ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
  simp only [entries, mem_filter, mem_product, mem_range]
  omega

private lemma mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n + 1), rowSum r u v d := by
  unfold mass entries rowSum
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n + 1)).filter (fun k => 1 ≤ k ∧ k + 1 ≤ r)) = Ioc 0 (r - 1) := by
    ext k; simp only [mem_filter, mem_range, mem_Ioc]; omega
  rw [← he, sum_filter]

private lemma mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n + 1) u v d = mass n u v d + rowSum (n + 1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n + 1)]

private lemma full_row (n : ℕ) : rowPrefix (n + 1) n + 2 = 2^(n + 1) := by
  have h := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n + 1), (n + 1).choose x = 1 + rowPrefix (n + 1) n := by
    have he : range (n + 1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he, sum_insert (by simp), Nat.choose_zero_right]; rfl
  rw [hh, Nat.choose_self] at h
  omega

private lemma total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass, entries, total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : rowSum (n + 1) 0 0 0 = rowPrefix (n + 1) n := by simp [rowSum, rowPrefix]
    rw [h]
    have h1 := full_row n
    have h2 : n + 1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n + 1), pow_succ 2 n]
    omega

private lemma complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + weightOf (upper n u v d) = total n := by
  have heq : weightOf (upper n u v d) = mass n (-u) (-v) (-d - 1) := by
    unfold weightOf upper mass wt
    congr 1; apply filter_congr; intro p _; simp only [neg_mul]; omega
  rw [heq, ← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold rowSum; rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega

private lemma prefix_step (r k : ℕ) : rowPrefix r (k + 1) = rowPrefix r k + r.choose (k + 1) :=
  sum_Ioc_succ_top (by omega) _

private lemma prefix_pascal (t k : ℕ) :
    rowPrefix (t + 1) (k + 1) = rowPrefix t (k + 1) + rowPrefix t k + 1 := by
  induction k with
  | zero => simp [rowPrefix]
  | succ k ih =>
    rw [prefix_step (t + 1), ih, prefix_step t (k + 1), Nat.choose_succ_succ]
    have e := prefix_step t k
    simp only [Nat.succ_eq_add_one] at *
    omega

private lemma column_total (t j : ℕ) (hj : 0 < j) (hjt : j ≤ t) :
    weightOf ((entries t).filter (fun p => p.2 = j)) + 1 = (t + 1).choose (j + 1) := by
  have he : weightOf ((entries t).filter (fun p => p.2 = j)) = ∑ r ∈ Ioc j t, r.choose j := by
    unfold weightOf
    apply sum_nbij' Prod.fst (fun r => (r, j))
    · intro p hp
      obtain ⟨he, hy⟩ := mem_filter.mp hp
      obtain ⟨_, _, _⟩ := entry_iff.mp he
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro r hr
      obtain ⟨lo, hi⟩ := mem_Ioc.mp hr
      exact mem_filter.mpr ⟨entry_iff.mpr ⟨hi, hj, lo⟩, rfl⟩
    · intro p hp; exact Prod.ext rfl (mem_filter.mp hp).2.symm
    · intro _ _; rfl
    · intro p hp; simp [wt, (mem_filter.mp hp).2]
  rw [he, ← Nat.sum_Icc_choose t j]
  have hset : Icc j t = insert j (Ioc j t) := by ext r; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [hset, sum_insert (by simp), Nat.choose_self, add_comm]

private lemma tail_prefix (t k : ℕ) (hk : k < t) :
    weightOf (tailCols t (t - k)) + k = rowPrefix (t + 1) k := by
  induction k with
  | zero =>
    have he : tailCols t (t - 0) = ∅ := by
      ext p; simp only [tailCols, mem_filter, entry_iff, notMem_empty, iff_false]; omega
    rw [he]; simp [weightOf, rowPrefix]
  | succ k ih =>
    let j := t - (k + 1)
    have he : weightOf (tailCols t j) = weightOf (tailCols t (t - k)) +
        weightOf ((entries t).filter (fun p => p.2 = j)) := by
      unfold weightOf tailCols
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro p _; dsimp [j]; split_ifs <;> omega
    have col := column_total t j (by dsimp [j]; omega) (by dsimp [j]; omega)
    have sym : (t + 1).choose (j + 1) = (t + 1).choose (k + 1) :=
      Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
    specialize ih (by omega)
    rw [sym] at col
    rw [prefix_step]
    change weightOf (tailCols t j) + (k + 1) = _
    omega

private lemma cut_prefix (t : ℕ) (a b d : ℤ) (hb : 0 < b) :
    ∃ k ≤ t, rowSum (t + 1) a b d = rowPrefix (t + 1) k ∧
      (0 < k → a * ((t : ℤ) + 1) + b * k ≤ d) ∧
      (k < t → d < a * ((t : ℤ) + 1) + b * (k + 1)) := by
  let s := (Ioc 0 t).filter (fun j : ℕ => a * ((t : ℤ) + 1) + b * j ≤ d)
  have hr : rowSum (t + 1) a b d = ∑ j ∈ s, (t + 1).choose j := by
    simp [rowSum, s, sum_filter]
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hkm : k ∈ s := max'_mem ..
    obtain ⟨hi, hd⟩ := mem_filter.mp hkm
    obtain ⟨_, hkt⟩ := mem_Ioc.mp hi
    have es : s = Ioc 0 k := by
      ext j; constructor
      · intro hj; exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
      · intro hj
        have hp := mem_Ioc.mp hj
        have hm : b * (j : ℤ) ≤ b * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hb.le
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1, hp.2.trans hkt⟩, by omega⟩
    refine ⟨k, hkt, by simpa only [es, rowPrefix] using hr, fun _ => hd, ?_⟩
    intro h; by_contra! g
    have hj : k + 1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by push_cast; exact g⟩
    have := le_max' s (k + 1) hj
    change k + 1 ≤ k at this; omega
  · have e := not_nonempty_iff_eq_empty.mp hs
    refine ⟨0, Nat.zero_le _, by simp [hr, e, rowPrefix], by omega, fun h => ?_⟩
    by_contra! g
    have h1 : 1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by simpa using g⟩
    simp [e] at h1

private lemma upper_split_row (m : ℕ) (hm : 2 ≤ m) (a b d : ℤ) (hb : 0 < b) :
    ∃ h1 ≤ m - 1, weightOf (upper m a b d) = rowPrefix m h1 + weightOf (upper (m - 1) a b d) ∧
      (0 < h1 → d < a * (m : ℤ) + b * ((m : ℤ) - h1)) ∧
      (h1 < m - 1 → a * (m : ℤ) + b * ((m : ℤ) - h1 - 1) ≤ d) := by
  let topRow := (upper m a b d).filter (fun p => p.1 = m)
  have hpart : weightOf (upper m a b d) = weightOf topRow + weightOf (upper (m - 1) a b d) := by
    have hunion : upper m a b d = topRow ∪ upper (m - 1) a b d := by
      ext p; simp only [topRow, upper, mem_union, mem_filter, entry_iff]; omega
    have hdisj : Disjoint topRow (upper (m - 1) a b d) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [topRow, upper, mem_filter, entry_iff] at hp1 hp2
      omega
    unfold weightOf; rw [hunion, Finset.sum_union hdisj]
  let s := (Ioc 0 (m - 1)).filter (fun j : ℕ => d < a * (m : ℤ) + b * ((m : ℤ) - j))
  have htop : weightOf topRow = ∑ j ∈ s, m.choose j := by
    unfold weightOf
    apply sum_nbij' (fun p => m - p.2) (fun j => (m, m - j))
    · intro p hp
      simp only [topRow, upper, mem_filter, entry_iff] at hp
      simp only [s, mem_filter, mem_Ioc]
      have hcast : ((m - p.2 : ℕ) : ℤ) = (m : ℤ) - (p.2 : ℤ) := Nat.cast_sub (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hcast]; rw [hp.2] at hp; linarith [hp.1.2]
    · intro j hj
      simp only [s, mem_filter, mem_Ioc] at hj
      simp only [topRow, upper, mem_filter, entry_iff]
      have hcast : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
      refine ⟨⟨⟨le_refl m, by omega, by omega⟩, ?_⟩, trivial⟩
      rw [hcast]; exact hj.2
    · intro p hp
      simp only [topRow, upper, mem_filter, entry_iff] at hp
      exact Prod.ext hp.2.symm (by omega)
    · intro j hj
      simp only [s, mem_filter, mem_Ioc] at hj
      omega
    · intro p hp
      simp only [topRow, upper, mem_filter, entry_iff] at hp
      simp only [wt, hp.2]
      exact (Nat.choose_symm (by omega : p.2 ≤ m)).symm
  by_cases hs : s.Nonempty
  · let h1 := s.max' hs
    have h1m : h1 ∈ s := max'_mem ..
    obtain ⟨hi, hd⟩ := mem_filter.mp h1m
    obtain ⟨_, h1le⟩ := mem_Ioc.mp hi
    have es : s = Ioc 0 h1 := by
      ext j; constructor
      · intro hj; exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
      · intro hj
        have hp := mem_Ioc.mp hj
        have hmul : b * (j : ℤ) ≤ b * (h1 : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hb.le
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1, hp.2.trans h1le⟩, by linarith⟩
    refine ⟨h1, h1le, by rw [hpart, htop, es]; rfl, fun _ => hd, ?_⟩
    intro hlt; by_contra! g
    have hj : h1 + 1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by push_cast; linarith⟩
    have := le_max' s (h1 + 1) hj
    change h1 + 1 ≤ h1 at this; omega
  · have e := not_nonempty_iff_eq_empty.mp hs
    refine ⟨0, Nat.zero_le _, by rw [hpart, htop, e]; simp [rowPrefix], by omega, fun hlt => ?_⟩
    by_contra! g
    have h1 : 1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by simp at g ⊢; linarith⟩
    simp [e] at h1

private lemma pin_h1_and_bracket (m : ℕ) (hm : 300 ≤ m) (a b d : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hq : a^2 + 4 * ((m + 1 : ℕ) : ℤ) * a * b < (((m + 1 : ℕ) : ℤ) * b)^2)
    (h5 : ((m + 1 : ℕ) : ℤ) * b < 5 * a)
    (heq : ∑ p ∈ (entries (m + 1)).filter (fun p => d < a * (p.1 : ℤ) + b * p.2), p.1.choose p.2 =
      ∑ p ∈ (entries (m + 1)).filter (fun p => a * (p.1 : ℤ) + b * p.2 ≤ d), p.1.choose p.2) :
    ∃ t : ℕ, 1 ≤ t ∧ 5 * t ≤ 2 * m - 3 ∧ 37 * m ≤ 100 * t ∧
      (m.choose (t + 1) : ℚ) ≤ S0 m t ∧
      S0 m t ≤ (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) := by
  have hmass_eq : mass (m + 1) a b d = weightOf (upper (m + 1) a b d) := heq.symm
  have hcomp1 := complement (m + 1) a b d
  have hcomp0 := complement m a b d
  have hmsucc := mass_succ m a b d
  have hpow : 2 * (m + 2) ≤ 2^(m + 2) := by
    have hlt := Nat.lt_two_pow_self (n := m + 1)
    rw [pow_succ]; omega
  have hpow0 : 2 * (m + 1) ≤ 2^(m + 1) := by
    have hlt := Nat.lt_two_pow_self (n := m)
    rw [pow_succ]; omega
  have hbal_row : rowSum (m + 1) a b d = weightOf (upper m a b d) + m := by
    unfold total at hcomp1 hcomp0
    rw [pow_succ 2 (m + 1)] at hcomp1
    omega
  obtain ⟨t, htm, hrow_eq, ht_lo_cut, ht_hi_cut⟩ := cut_prefix m a b d hb
  obtain ⟨h1, hh1m, hup_eq, hh1_lo, hh1_hi⟩ := upper_split_row m (by omega) a b d hb
  have hbal : rowPrefix (m + 1) t = rowPrefix m h1 + weightOf (upper (m - 1) a b d) + m := by
    omega
  have ht_pos : 0 < t := by
    by_contra ht0; have : t = 0 := by omega
    subst this; simp [rowPrefix] at hbal; omega
  have ht_lt : t < m := by
    by_contra hge; have htm_eq : t = m := by omega
    rw [htm_eq] at hbal
    have hfr := full_row m
    have hup_le : weightOf (upper m a b d) ≤ total m := by omega
    unfold total at hup_le
    omega
  have hh1_pos : 0 < h1 := by
    by_contra h0; have : h1 = 0 := by omega
    subst this
    have hcut0 := hh1_hi (by omega)
    have hemp : upper (m - 1) a b d = ∅ := by
      ext p; simp only [upper, mem_filter, entry_iff, notMem_empty, iff_false]
      rintro ⟨⟨hr, hk1, hkr⟩, hgt⟩
      have h1 : a * (p.1 : ℤ) ≤ a * ((m : ℤ) - 1) := mul_le_mul_of_nonneg_left (by omega) ha.le
      have h2 : b * (p.2 : ℤ) ≤ b * ((m : ℤ) - 2) := mul_le_mul_of_nonneg_left (by omega) hb.le
      simp at hcut0; linarith
    rw [hemp, show rowPrefix m 0 = 0 by simp [rowPrefix], show weightOf ∅ = 0 by simp [weightOf]] at hbal
    have hge1 : m + 1 ≤ rowPrefix (m + 1) t := by
      unfold rowPrefix
      have hmem : 1 ∈ Ioc 0 t := mem_Ioc.mpr ⟨by omega, by omega⟩
      have hle := Finset.single_le_sum (f := fun k => (m + 1).choose k) (fun _ _ => Nat.zero_le _) hmem
      rw [Nat.choose_one_right] at hle; exact hle
    omega
  have hh1_lt : h1 < m - 1 := by
    by_contra hge; have : h1 = m - 1 := by omega
    subst this
    have h1 := ht_lo_cut ht_pos
    have h2 := hh1_lo (by omega)
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hcast] at h2
    have hbt : b * 1 ≤ b * (t : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ht_pos) hb.le
    linarith
  have hslope_hi : 5 * (t + h1) < 4 * m := by
    have hc1 := ht_lo_cut ht_pos
    have hc2 := hh1_lo hh1_pos
    have ha_lt : a < b * ((m : ℤ) - t - h1) := by linarith
    have hm1 : ((m + 1 : ℕ) : ℤ) * b < 5 * (b * ((m : ℤ) - t - h1)) := by linarith
    have : ((m + 1 : ℕ) : ℤ) < 5 * ((m : ℤ) - t - h1) := by nlinarith only [hb, hm1]
    omega
  have ha_25 : 25 * a < 6 * ((m + 1 : ℕ) : ℤ) * b := by
    by_contra! hge
    set M : ℤ := ((m + 1 : ℕ) : ℤ) * b
    have hM : 0 < M := by positivity
    have hge' : 6 * M ≤ 25 * a := by simpa only [M, mul_assoc] using hge
    have hq' : a^2 + 4 * M * a < M^2 := by
      have h4 : 4 * M * a = 4 * ((m + 1 : ℕ) : ℤ) * a * b := by dsimp [M]; ring
      rw [h4]; exact hq
    have h1 : 36 * M^2 ≤ 625 * a^2 := by nlinarith only [hge', hM, ha]
    have h2 : 600 * M^2 ≤ 2500 * M * a := by nlinarith only [hge', hM]
    have hM2 : 0 < M^2 := sq_pos_of_pos hM
    linarith only [hq', h1, h2, hM2]
  have hslope_lo : 19 * m - 56 < 25 * (t + h1) := by
    have hc1 := hh1_hi hh1_lt
    have hc2 := ht_hi_cut ht_lt
    have hlt : b * ((m : ℤ) - t - h1 - 2) < a := by linarith
    have hm1 : 25 * (b * ((m : ℤ) - t - h1 - 2)) < 6 * ((m + 1 : ℕ) : ℤ) * b := by linarith
    have : 25 * ((m : ℤ) - t - h1 - 2) < 6 * ((m + 1 : ℕ) : ℤ) := by nlinarith only [hb, hm1]
    omega
  have hS0_eq : (rowPrefix m (t - 1) : ℚ) + 1 = S0 m t := by
    unfold S0 rowPrefix
    have hset : range t = insert 0 (Ioc 0 (t - 1)) := by ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega
    rw [hset, sum_insert (by simp), Nat.choose_zero_right]; push_cast; ring
  have hpp : rowPrefix (m + 1) t = rowPrefix m t + rowPrefix m (t - 1) + 1 := by
    have h := prefix_pascal m (t - 1)
    have h1 : t - 1 + 1 = t := by omega
    rw [h1] at h; exact h
  -- Exclude h1 <= t
  have hh1_gt_t : t < h1 := by
    by_contra! hle
    have h50t : 19 * m - 56 < 50 * t := by omega
    have hpref_le : rowPrefix m h1 ≤ rowPrefix m t :=
      sum_le_sum_of_subset (Ioc_subset_Ioc_right hle)
    let jmax0 := (3 * m) / 5 - t
    have hsub_up : upper (m - 1) a b d ⊆ tailCols (m - 1) ((m - 1) - jmax0) := by
      intro p hp
      obtain ⟨hent, hgt⟩ := mem_filter.mp hp
      obtain ⟨hr, hk1, hkr⟩ := entry_iff.mp hent
      refine mem_filter.mpr ⟨hent, ?_⟩
      have h1 := ht_lo_cut ht_pos
      have hrle : a * (p.1 : ℤ) ≤ a * ((m : ℤ) - 1) := mul_le_mul_of_nonneg_left (by omega) ha.le
      have h2a : 2 * a < b * ((p.2 : ℤ) - t) := by linarith
      have h2m : 2 * ((m + 1 : ℕ) : ℤ) * b < 5 * (b * ((p.2 : ℤ) - t)) := by linarith
      have : 2 * ((m + 1 : ℕ) : ℤ) < 5 * ((p.2 : ℤ) - t) := by nlinarith only [hb, h2m]
      omega
    have hup_le : weightOf (upper (m - 1) a b d) ≤ rowPrefix m jmax0 := by
      have h1 : weightOf (upper (m - 1) a b d) ≤ weightOf (tailCols (m - 1) ((m - 1) - jmax0)) :=
        sum_le_sum_of_subset hsub_up
      have htp := tail_prefix (m - 1) jmax0 (by omega)
      rw [show m - 1 + 1 = m by omega] at htp
      omega
    have hch_ge : m ≤ m.choose (jmax0 + 1) := by
      have h1 : m.choose 1 ≤ m.choose (jmax0 + 1) :=
        choose_mono_half m 1 (jmax0 + 1) (by omega) (by omega)
      rwa [Nat.choose_one_right] at h1
    have hrp_gt : rowPrefix m jmax0 + m ≤ rowPrefix m (t - 1) := by
      have hsub : Ioc 0 (jmax0 + 1) ⊆ Ioc 0 (t - 1) := Ioc_subset_Ioc_right (by omega)
      have hle2 : rowPrefix m (jmax0 + 1) ≤ rowPrefix m (t - 1) := sum_le_sum_of_subset hsub
      rw [prefix_step] at hle2
      omega
    omega
  -- Exclude h1 >= t + 2
  have hh1_le_t1 : h1 ≤ t + 1 := by
    by_contra! hge
    have h5t : 5 * t < 2 * m - 5 := by omega
    have hsub : Ioc 0 (t + 2) ⊆ Ioc 0 h1 := Ioc_subset_Ioc_right hge
    have hle2 : rowPrefix m (t + 2) ≤ rowPrefix m h1 := sum_le_sum_of_subset hsub
    rw [prefix_step, prefix_step] at hle2
    have hS0_ge : (m.choose (t + 1) : ℚ) + (m.choose (t + 2) : ℚ) ≤ S0 m t := by
      have hnat : m.choose (t + 1) + m.choose (t + 2) ≤ rowPrefix m (t - 1) + 1 := by
        rw [show t + 1 + 1 = t + 2 by omega] at hle2; omega
      have hq : ((m.choose (t + 1) + m.choose (t + 2) : ℕ) : ℚ) ≤ ((rowPrefix m (t - 1) + 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      linarith
    have hQ0 := (S0_bounds m t ht_pos (by omega)).2.2.2
    have hch_prev := choose_pred_eq m t ht_pos (by omega)
    have hct_pos : (0 : ℚ) < (m.choose t : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ m)
    have hQ0_ub : Q0 m (t - 1) * (t : ℚ) / ((m : ℚ) - t + 1) ≤ 5 / 2 := by
      unfold Q0
      rw [Nat.cast_sub ht_pos]; push_cast
      have h5t' : 5 * t + 5 < 2 * m := by omega
      have h5tq : 5 * (t : ℚ) + 5 < 2 * (m : ℚ) := by exact_mod_cast h5t'
      have hm_q : (300 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hu : (0 : ℚ) < (m : ℚ) - 2 * ((t : ℚ) - 1) + 1 := by linarith
      have hmt : (0 : ℚ) < (m : ℚ) - (t : ℚ) + 1 := by linarith
      rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (mul_pos hu hmt)]
      nlinarith only [h5tq, hm_q, hu, hmt]
    have hS0_ub : S0 m t ≤ (5 / 2 : ℚ) * (m.choose t : ℚ) := by
      rw [hch_prev] at hQ0
      have hrew : Q0 m (t - 1) * ((m.choose t : ℚ) * (t : ℚ) / ((m : ℚ) - t + 1)) =
          (Q0 m (t - 1) * (t : ℚ) / ((m : ℚ) - t + 1)) * (m.choose t : ℚ) := by ring
      rw [hrew] at hQ0
      nlinarith only [hQ0, hQ0_ub, hct_pos]
    have hch1 : (3 : ℚ) / 2 * (m.choose t : ℚ) ≤ (m.choose (t + 1) : ℚ) := by
      have h := choose_ratio_step m t (by omega)
      have hq : (3 : ℚ) * (m.choose t : ℚ) ≤ 2 * (m.choose (t + 1) : ℚ) := by exact_mod_cast h
      linarith
    have hch2 : (7 : ℚ) / 5 * (m.choose (t + 1) : ℚ) ≤ (m.choose (t + 2) : ℚ) := by
      have hnat : 7 * m.choose (t + 1) ≤ 5 * m.choose (t + 2) := by
        refine Nat.le_of_mul_le_mul_right (c := t + 2) ?_ (by omega)
        have h := Nat.choose_succ_right_eq m (t + 1)
        calc 7 * m.choose (t + 1) * (t + 2) = m.choose (t + 1) * (7 * (t + 2)) := by ring
          _ ≤ m.choose (t + 1) * (5 * (m - (t + 1))) := Nat.mul_le_mul_left _ (by omega)
          _ = 5 * (m.choose (t + 1) * (m - (t + 1))) := by ring
          _ = 5 * (m.choose (t + 2) * (t + 2)) := by rw [← h]
          _ = 5 * m.choose (t + 2) * (t + 2) := by ring
      have hq : (7 : ℚ) * (m.choose (t + 1) : ℚ) ≤ 5 * (m.choose (t + 2) : ℚ) := by exact_mod_cast hnat
      linarith
    linarith
  have hh1_eq : h1 = t + 1 := by omega
  subst hh1_eq
  rw [prefix_step] at hbal
  have hS0_lo : (m.choose (t + 1) : ℚ) ≤ S0 m t := by
    have hnat : m.choose (t + 1) ≤ rowPrefix m (t - 1) + 1 := by omega
    have hq : (m.choose (t + 1) : ℚ) ≤ (rowPrefix m (t - 1) : ℚ) + 1 := by exact_mod_cast hnat
    linarith
  -- Upper bound on upper (m - 1) using a > b*(m - 2*t - 3)
  let jmax := 3 * t + 4 - m
  have hsub_up : upper (m - 1) a b d ⊆ tailCols (m - 1) ((m - 1) - jmax) := by
    intro p hp
    obtain ⟨hent, hgt⟩ := mem_filter.mp hp
    obtain ⟨hr, hk1, hkr⟩ := entry_iff.mp hent
    refine mem_filter.mpr ⟨hent, ?_⟩
    have h1 := ht_lo_cut ht_pos
    have h2 := hh1_hi hh1_lt
    have h3 := ht_hi_cut ht_lt
    have ha_lb : b * ((m : ℤ) - 2 * t - 3) < a := by push_cast at h2; linarith
    have hrle : a * (p.1 : ℤ) ≤ a * ((m : ℤ) - 1) := mul_le_mul_of_nonneg_left (by omega) ha.le
    have h2a : 2 * a < b * ((p.2 : ℤ) - t) := by linarith
    have : 2 * (b * ((m : ℤ) - 2 * t - 3)) < b * ((p.2 : ℤ) - t) := by linarith
    have : 2 * ((m : ℤ) - 2 * t - 3) < (p.2 : ℤ) - t := by nlinarith only [hb, ‹2 * (b * ((m : ℤ) - 2 * t - 3)) < b * ((p.2 : ℤ) - t)›]
    omega
  have hup_le : weightOf (upper (m - 1) a b d) ≤ rowPrefix m jmax := by
    have h1 : weightOf (upper (m - 1) a b d) ≤ weightOf (tailCols (m - 1) ((m - 1) - jmax)) :=
      sum_le_sum_of_subset hsub_up
    have htp := tail_prefix (m - 1) jmax (by omega)
    rw [show m - 1 + 1 = m by omega] at htp
    omega
  have herr := err_bound m t jmax hm (by omega) (by omega) (by omega)
  have hS0_hi : S0 m t ≤ (m.choose (t + 1) : ℚ) +
      (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) := by
    have hnat : rowPrefix m (t - 1) + 1 ≤ m.choose (t + 1) + (m + rowPrefix m jmax) := by omega
    have hq : S0 m t ≤ (m.choose (t + 1) : ℚ) + ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) := by
      have hnat' : rowPrefix m (t - 1) + 1 ≤ m.choose (t + 1) + (m + ∑ j ∈ Ioc 0 jmax, m.choose j) := hnat
      have hcast : ((rowPrefix m (t - 1) + 1 : ℕ) : ℚ) ≤ ((m.choose (t + 1) + (m + ∑ j ∈ Ioc 0 jmax, m.choose j) : ℕ) : ℚ) := by
        exact_mod_cast hnat'
      have h1 : ((rowPrefix m (t - 1) + 1 : ℕ) : ℚ) = (rowPrefix m (t - 1) : ℚ) + 1 := by push_cast; rfl
      have h2 : ((m.choose (t + 1) + (m + ∑ j ∈ Ioc 0 jmax, m.choose j) : ℕ) : ℚ) =
          (m.choose (t + 1) : ℚ) + ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) := by push_cast; ring
      linarith
    have hu_pos : (0 : ℚ) < 1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3 := by
      have : 2 * (t - 1) ≤ m := by omega
      have : (2 * (t - 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast this
      have : (1 : ℚ) ≤ (m : ℚ) - 2 * (t - 1 : ℕ) + 1 := by linarith
      positivity
    have hdiv : ((m + ∑ j ∈ Ioc 0 jmax, m.choose j : ℕ) : ℚ) ≤
        (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3) := by
      rw [le_div_iff₀ hu_pos]; exact herr
    linarith
  exact ⟨t, ht_pos, by omega, by omega, hS0_lo, hS0_hi⟩



/-! ### Part E: Fast kernel finite check (300 <= m < 25000) and final bridge -/

private def inBracket (m t : ℤ) : Bool :=
  let j := t - 1
  let u := m - 2 * j + 1
  if u ≤ 0 then true
  else
    let q2n := (m - j + 1) * u^2 * (u + 2)^2 * (u + 4)
      - j * (m + 1) * u * (u + 2) * (u + 4)
      + j * (m + 1) * (u^2 + 6 * u * j + 8 * j)
    let q2d := u^3 * (u + 2)^2 * (u + 4)
    if q2n * t * (t + 1) < (m - t) * (m - t + 1) * q2d then false
    else
      let qlon := q2n * u^4 - j * (m + 1) * (u^2 + 20 * j * u + 60 * j^2) * (u + 2)^2 * (u + 4)
      let qlod := u^7 * (u + 2)^2 * (u + 4)
      let lhs := 1000 * qlon * t * (t + 1) - u^4 * (u + 2)^2 * (u + 4) * (m - t + 1) * (t + 1)
      let rhs := 1000 * (m - t) * (m - t + 1) * qlod
      lhs ≤ rhs

private def isExceptional (m t : ℤ) : Bool :=
  (m == 332 && t == 128) || (m == 455 && t == 175) ||
  (m == 1489 && t == 570) || (m == 2887 && t == 1104) ||
  (m == 3730 && t == 1426) || (m == 8000 && t == 3057)

private def checkA (m : ℕ) (a : ℤ) : Bool :=
  if (15 * (m : ℤ) + 15 - a) % 10 == 0 then
    let B : ℤ := 5 * (m : ℤ) + 1
    let D : ℤ := a * a - 5 * B * B
    if 0 < D && D < 8120 && D % 100 == 20 then
      let t : ℤ := (15 * (m : ℤ) + 15 - a) / 10
      !inBracket (m : ℤ) t || isExceptional (m : ℤ) t
    else true
  else true

private def checkM (m : ℕ) : Bool :=
  let a0 : ℤ := (11180339887 * (m : ℤ) + 2236067977) / 1000000000
  checkA m (a0 + 1) && checkA m (a0 + 2) && checkA m (a0 + 3)

private def checkTree : ℕ → ℕ → Bool
  | 0, lo => checkM lo
  | k + 1, lo => checkTree k lo && checkTree k (lo + 2 ^ k)

private lemma checkTree_spec (k lo : ℕ) (h : checkTree k lo = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + 2 ^ k → checkM m = true := by
  induction k generalizing lo with
  | zero =>
    intro m h1 h2
    have hm : m = lo := by omega
    subst hm; exact h
  | succ k ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases hmid : m < lo + 2 ^ k
    · exact ih lo h.1 m h1 hmid
    · exact ih (lo + 2 ^ k) h.2 m (by omega) (by rw [pow_succ] at h2; omega)

set_option maxHeartbeats 4000000 in
private lemma check_300_25000 :
    checkTree 14 300 = true ∧ checkTree 13 16684 = true ∧ checkTree 7 24876 = true := by
  decide

private lemma D_mod_100 (m t : ℤ) :
    ((10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2) % 100 = 20 := by
  set A' : ℤ := 2 * t - 3 * m - 3
  set B : ℤ := 5 * m + 1
  have h1 : (10 * t - 15 * m - 15)^2 - 5 * (5 * m + 1)^2 = 5 * (5 * A'^2 - B^2) := by
    dsimp [A', B]; ring
  rw [h1]
  have hmod5 : (5 * A'^2 - B^2) % 5 = 4 := by
    have : 5 * A'^2 - B^2 = 5 * (A'^2 - 5 * m^2 - 2 * m - 1) + 4 := by dsimp [B]; ring
    rw [this]; omega
  have hmod4 : (5 * A'^2 - B^2) % 4 = 0 := by
    have hpar : A' + B = 2 * (t + m - 1) := by dsimp [A', B]; ring
    rcases Int.emod_two_eq_zero_or_one A' with hA | hA
    · have hB : B % 2 = 0 := by omega
      obtain ⟨k1, hk1⟩ : ∃ k1, A' = 2 * k1 := ⟨A' / 2, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, B = 2 * k2 := ⟨B / 2, by omega⟩
      rw [hk1, hk2]
      have : 5 * (2 * k1)^2 - (2 * k2)^2 = 4 * (5 * k1^2 - k2^2) := by ring
      rw [this]; omega
    · have hB : B % 2 = 1 := by omega
      obtain ⟨k1, hk1⟩ : ∃ k1, A' = 2 * k1 + 1 := ⟨A' / 2, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, B = 2 * k2 + 1 := ⟨B / 2, by omega⟩
      rw [hk1, hk2]
      have : 5 * (2 * k1 + 1)^2 - (2 * k2 + 1)^2 = 4 * (5 * k1^2 + 5 * k1 - k2^2 - k2 + 1) := by ring
      rw [this]; omega
  omega

private lemma cleared_Q_ineqs (m t : ℕ) (hm : 300 ≤ m) (ht1 : 1 ≤ t) (ht_hi : 5 * t ≤ 2 * m - 3)
    (hS0_lo : (m.choose (t + 1) : ℚ) ≤ S0 m t)
    (hS0_hi : S0 m t ≤ (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * ((m : ℚ) - 2 * (t - 1 : ℕ) + 1)^3)) :
    let mi : ℤ := (m : ℤ)
    let ti : ℤ := (t : ℤ)
    let ji : ℤ := ti - 1
    let ui : ℤ := mi - 2 * ji + 1
    let q1n := (mi - ji + 1) * ui * (ui + 2) - ji * (mi + 1)
    let q2n := (mi - ji + 1) * ui^2 * (ui + 2)^2 * (ui + 4) - ji * (mi + 1) * ui * (ui + 2) * (ui + 4) +
      ji * (mi + 1) * (ui^2 + 6 * ui * ji + 8 * ji)
    let qlon := q2n * ui^4 - ji * (mi + 1) * (ui^2 + 20 * ji * ui + 60 * ji^2) * (ui + 2)^2 * (ui + 4)
    q1n * ti * (ti + 1) * 100 - (mi - ti) * (mi - ti + 1) * ui^2 * (ui + 2) * 100 - (ui + 2) * (mi - ti + 1) * (ti + 1) ≤ 0 ∧
    (mi - ti) * (mi - ti + 1) * ui^3 * (ui + 2)^2 * (ui + 4) ≤ q2n * ti * (ti + 1) ∧
    qlon * ti * (ti + 1) * 1000 - ui^4 * (ui + 2)^2 * (ui + 4) * (mi - ti + 1) * (ti + 1) ≤
      (mi - ti) * (mi - ti + 1) * ui^7 * (ui + 2)^2 * (ui + 4) * 1000 := by
  intro mi ti ji ui q1n q2n qlon
  obtain ⟨hQ1_s, hQlo_s, hQ2_s, _⟩ := S0_bounds m t ht1 (by omega)
  have hct_pos : (0 : ℚ) < (m.choose t : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ m)
  have hch_prev := choose_pred_eq m t ht1 (by omega)
  have hch_next : (m.choose (t + 1) : ℚ) = (m.choose t : ℚ) * ((m : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq m t
    have hq := congrArg (Nat.cast (R := ℚ)) h
    push_cast at hq
    rw [Nat.cast_sub (by omega : t ≤ m)] at hq
    have hp : ((t : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hp]; linarith
  have hji_q : ((t - 1 : ℕ) : ℚ) = (ji : ℚ) := by dsimp [ji, ti]; rw [Nat.cast_sub ht1]; push_cast; rfl
  have hui_q : (m : ℚ) - 2 * ((t - 1 : ℕ) : ℚ) + 1 = (ui : ℚ) := by dsimp [ui, mi]; rw [hji_q]; push_cast; ring
  have hui_pos : (1 : ℚ) ≤ (ui : ℚ) := by
    have : (1 : ℤ) ≤ ui := by dsimp [ui, ji, mi, ti]; omega
    exact_mod_cast this
  have hmt_pos : (0 : ℚ) < (mi : ℚ) - (ti : ℚ) + 1 := by
    have : (0 : ℤ) < mi - ti + 1 := by dsimp [mi, ti]; omega
    exact_mod_cast this
  have ht1_pos : (0 : ℚ) < (ti : ℚ) + 1 := by positivity
  have hQ1_rat : Q1 m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) ≤
      ((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) + 1 / (100 * (ui : ℚ)^2) := by
    have h1 : Q1 m (t - 1) * (m.choose (t - 1) : ℚ) ≤
        (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * (ui : ℚ)^3) := by
      rw [hui_q] at hS0_hi; linarith
    have h100 : (m.choose t : ℚ) / (1000 * (ui : ℚ)^3) ≤ (m.choose t : ℚ) / (100 * (ui : ℚ)^2) := by
      apply div_le_div_of_nonneg_left hct_pos.le (by positivity)
      nlinarith only [hui_pos]
    rw [hch_prev, hch_next] at h1
    have hcomb : Q1 m (t - 1) * ((m.choose t : ℚ) * (t : ℚ) / ((m : ℚ) - (t : ℚ) + 1)) ≤
        (m.choose t : ℚ) * ((m : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) + (m.choose t : ℚ) / (100 * (ui : ℚ)^2) := by
      linarith
    have hrew1 : Q1 m (t - 1) * ((m.choose t : ℚ) * (t : ℚ) / ((m : ℚ) - (t : ℚ) + 1)) =
        (Q1 m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    have hrew2 : (m.choose t : ℚ) * ((m : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) + (m.choose t : ℚ) / (100 * (ui : ℚ)^2) =
        (((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) + 1 / (100 * (ui : ℚ)^2)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    rw [hrew1, hrew2] at hcomb
    exact le_of_mul_le_mul_right hcomb hct_pos
  have hQ2_rat : ((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) ≤
      Q2 m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) := by
    have h1 : (m.choose (t + 1) : ℚ) ≤ Q2 m (t - 1) * (m.choose (t - 1) : ℚ) := by linarith
    rw [hch_prev, hch_next] at h1
    have hrew1 : (m.choose t : ℚ) * ((m : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) =
        (((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    have hrew2 : Q2 m (t - 1) * ((m.choose t : ℚ) * (t : ℚ) / ((m : ℚ) - (t : ℚ) + 1)) =
        (Q2 m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    rw [hrew1, hrew2] at h1
    exact le_of_mul_le_mul_right h1 hct_pos
  have hQlo_rat : Qlo m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) - 1 / (1000 * (ui : ℚ)^3) ≤
      ((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) := by
    have h1 : Qlo m (t - 1) * (m.choose (t - 1) : ℚ) ≤
        (m.choose (t + 1) : ℚ) + (m.choose t : ℚ) / (1000 * (ui : ℚ)^3) := by
      rw [hui_q] at hS0_hi; linarith
    rw [hch_prev, hch_next] at h1
    have hrew1 : Qlo m (t - 1) * ((m.choose t : ℚ) * (t : ℚ) / ((m : ℚ) - (t : ℚ) + 1)) -
        (m.choose t : ℚ) / (1000 * (ui : ℚ)^3) =
        (Qlo m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) - 1 / (1000 * (ui : ℚ)^3)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    have hrew2 : (m.choose t : ℚ) * ((m : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) =
        (((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1)) * (m.choose t : ℚ) := by
      dsimp [mi, ti]; push_cast; ring
    have hsub : (Qlo m (t - 1) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) - 1 / (1000 * (ui : ℚ)^3)) * (m.choose t : ℚ) ≤
        (((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1)) * (m.choose t : ℚ) := by
      rw [← hrew1, ← hrew2]; linarith
    exact le_of_mul_le_mul_right hsub hct_pos
  have hQ1_eq : Q1 m (t - 1) = (q1n : ℚ) / ((ui : ℚ)^2 * ((ui : ℚ) + 2)) := by
    unfold Q1 Q0; dsimp only
    rw [hui_q, hji_q]
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    dsimp [q1n, mi, ti]; push_cast
    field_simp [hu0, hu2]
  have hQ2_eq : Q2 m (t - 1) = (q2n : ℚ) / ((ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4)) := by
    unfold Q2; dsimp only
    rw [hQ1_eq, hui_q, hji_q]
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    have hu4 : (ui : ℚ) + 4 ≠ 0 := by linarith
    dsimp [q2n, q1n, mi, ti]; push_cast
    field_simp [hu0, hu2, hu4]
  have hQlo_eq : Qlo m (t - 1) = (qlon : ℚ) / ((ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4)) := by
    unfold Qlo Eterm; dsimp only
    rw [hQ2_eq, hui_q, hji_q]
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    have hu4 : (ui : ℚ) + 4 ≠ 0 := by linarith
    dsimp [qlon, mi, ti]; push_cast
    field_simp [hu0, hu2, hu4]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ1_eq] at hQ1_rat
    have hden_pos : (0 : ℚ) < 100 * (ui : ℚ)^2 * ((ui : ℚ) + 2) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hQ1_rat hden_pos.le
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    have hL : (q1n : ℚ) / ((ui : ℚ)^2 * ((ui : ℚ) + 2)) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) *
        (100 * (ui : ℚ)^2 * ((ui : ℚ) + 2) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        (q1n : ℚ) * (ti : ℚ) * ((ti : ℚ) + 1) * 100 := by
      field_simp [hu0, hu2, hmt_pos.ne', ht1_pos.ne']
    have hR : (((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) + 1 / (100 * (ui : ℚ)^2)) *
        (100 * (ui : ℚ)^2 * ((ui : ℚ) + 2) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        ((mi : ℚ) - (ti : ℚ)) * ((mi : ℚ) - (ti : ℚ) + 1) * (ui : ℚ)^2 * ((ui : ℚ) + 2) * 100 +
        ((ui : ℚ) + 2) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1) := by
      field_simp [hu0, ht1_pos.ne']
    rw [hL, hR] at hmul
    have hq : ((q1n * ti * (ti + 1) * 100 - (mi - ti) * (mi - ti + 1) * ui^2 * (ui + 2) * 100 -
        (ui + 2) * (mi - ti + 1) * (ti + 1) : ℤ) : ℚ) ≤ 0 := by push_cast; linarith
    exact_mod_cast hq
  · rw [hQ2_eq] at hQ2_rat
    have hden_pos : (0 : ℚ) < (ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hQ2_rat hden_pos.le
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    have hu4 : (ui : ℚ) + 4 ≠ 0 := by linarith
    have hL : ((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) *
        ((ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        ((mi : ℚ) - (ti : ℚ)) * ((mi : ℚ) - (ti : ℚ) + 1) * (ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) := by
      field_simp [ht1_pos.ne']
    have hR : (q2n : ℚ) / ((ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4)) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) *
        ((ui : ℚ)^3 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        (q2n : ℚ) * (ti : ℚ) * ((ti : ℚ) + 1) := by
      field_simp [hu0, hu2, hu4, hmt_pos.ne']
    rw [hL, hR] at hmul
    have hq : (((mi - ti) * (mi - ti + 1) * ui^3 * (ui + 2)^2 * (ui + 4) : ℤ) : ℚ) ≤ ((q2n * ti * (ti + 1) : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq
  · rw [hQlo_eq] at hQlo_rat
    have hden_pos : (0 : ℚ) < 1000 * (ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hQlo_rat hden_pos.le
    have hu0 : (ui : ℚ) ≠ 0 := by linarith
    have hu2 : (ui : ℚ) + 2 ≠ 0 := by linarith
    have hu4 : (ui : ℚ) + 4 ≠ 0 := by linarith
    have hL : ((qlon : ℚ) / ((ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4)) * (ti : ℚ) / ((mi : ℚ) - (ti : ℚ) + 1) -
        1 / (1000 * (ui : ℚ)^3)) *
        (1000 * (ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        (qlon : ℚ) * (ti : ℚ) * ((ti : ℚ) + 1) * 1000 -
        (ui : ℚ)^4 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1) := by
      field_simp [hu0, hu2, hu4, hmt_pos.ne']
    have hR : ((mi : ℚ) - (ti : ℚ)) / ((ti : ℚ) + 1) *
        (1000 * (ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * ((mi : ℚ) - (ti : ℚ) + 1) * ((ti : ℚ) + 1)) =
        ((mi : ℚ) - (ti : ℚ)) * ((mi : ℚ) - (ti : ℚ) + 1) * (ui : ℚ)^7 * ((ui : ℚ) + 2)^2 * ((ui : ℚ) + 4) * 1000 := by
      field_simp [ht1_pos.ne']
    rw [hL, hR] at hmul
    have hq : ((qlon * ti * (ti + 1) * 1000 - ui^4 * (ui + 2)^2 * (ui + 4) * (mi - ti + 1) * (ti + 1) : ℤ) : ℚ) ≤
        (((mi - ti) * (mi - ti + 1) * ui^7 * (ui + 2)^2 * (ui + 4) * 1000 : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq

theorem excluded_high_slope (n : ℕ) (hn : 300 < n) (a b d : ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hq : a^2 + 4 * (n : ℤ) * a * b < ((n : ℤ) * b)^2)
    (h5 : (n : ℤ) * b < 5 * a) :
    (∑ p ∈ (entries n).filter (fun p => d < a * (p.1 : ℤ) + b * p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a * (p.1 : ℤ) + b * p.2 ≤ d), p.1.choose p.2 := by
  intro heq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 300 ≤ m := by omega
  obtain ⟨t, ht1, ht_hi, ht_lo, hS0_lo, hS0_hi⟩ :=
    pin_h1_and_bracket m hm a b d ha hb hq h5 heq
  obtain ⟨hQ1_int, hQ2_int, hQlo_int⟩ :=
    cleared_Q_ineqs m t hm ht1 ht_hi hS0_lo hS0_hi
  set mi : ℤ := (m : ℤ)
  set ti : ℤ := (t : ℤ)
  set B : ℤ := 5 * mi + 1
  set A : ℤ := 10 * ti - 15 * mi - 15
  set D : ℤ := A^2 - 5 * B^2
  have hAneg : A < 0 := by dsimp [A, mi, ti]; omega
  have hDmod : D % 100 = 20 := D_mod_100 mi ti
  have hDpos : 0 < D := by
    by_contra! hDle
    have hnegA : 11 * B ≤ 5 * (-A) := by dsimp [A, B, mi, ti]; omega
    have hK : 6 * (5 * B^2 - A^2) ≤ B^2 := by
      have hsq : 121 * B^2 ≤ 25 * A^2 := by nlinarith only [hnegA, hAneg, show 0 < B by dsimp [B, mi]; omega]
      linarith
    have hc := cert_Q1_neg_D mi ti (by dsimp [mi]; omega) hAneg hDle hK
    dsimp only at hc hQ1_int
    linarith
  have hDlt : D < 8120 := by
    by_contra! hDge
    have hc := cert_Q2_big_D mi ti (by dsimp [mi]; omega) hAneg hDge
    dsimp only at hc hQ2_int
    linarith
  have hm_lt : m < 25000 := by
    by_contra! hm_ge
    have hDle8020 : D ≤ 8020 := by omega
    have hc := cert_Qlo_large_m mi ti (by dsimp [mi]; omega) hAneg hDpos.le hDle8020
    dsimp only at hc hQlo_int
    linarith
  have hchkM : checkM m = true := by
    by_cases h1 : m < 16684
    · exact checkTree_spec 14 300 check_300_25000.1 m hm h1
    · by_cases h2 : m < 24876
      · exact checkTree_spec 13 16684 check_300_25000.2.1 m (by omega) h2
      · exact checkTree_spec 7 24876 check_300_25000.2.2 m (by omega) (by omega)
  set a_neg : ℤ := -A
  set a0 : ℤ := (11180339887 * mi + 2236067977) / 1000000000
  have ha_pos : 0 < a_neg := by omega
  have ha0_lo : 1000000000 * a0 ≤ 11180339887 * mi + 2236067977 := by dsimp [a0]; omega
  have ha0_hi : 11180339887 * mi + 2236067977 < 1000000000 * (a0 + 1) := by dsimp [a0]; omega
  have hmi_lo : (300 : ℤ) ≤ mi := by dsimp [mi]; omega
  have hmi_hi : mi < 25000 := by dsimp [mi]; omega
  have ha_ge : a0 + 1 ≤ a_neg := by
    have hsq1 : (11180339887 * mi + 2236067977)^2 < 5 * B^2 * 1000000000^2 := by
      have hdiff : 5 * B^2 * 1000000000^2 - (11180339887 * mi + 2236067977)^2 =
          11156827231 * mi^2 + 13407002802 * mi + 2235127471 := by dsimp [B]; ring
      have : 0 < (11156827231 : ℤ) * mi^2 + 13407002802 * mi + 2235127471 := by positivity
      linarith
    have hsq2 : (1000000000 * a0)^2 < (1000000000 * a_neg)^2 := by
      have ha0_nn : 0 ≤ a0 := by dsimp [a0]; omega
      have h1 : (1000000000 * a0)^2 ≤ (11180339887 * mi + 2236067977)^2 := by nlinarith only [ha0_lo, ha0_nn]
      have h2 : (1000000000 * a_neg)^2 = (5 * B^2 + D) * 1000000000^2 := by dsimp [a_neg, D]; ring
      nlinarith only [h1, hsq1, h2, hDpos]
    have : 1000000000 * a0 < 1000000000 * a_neg := by nlinarith only [hsq2, ha_pos]
    omega
  have ha_le : a_neg ≤ a0 + 3 := by
    have hsq1 : (5 * B^2 + 8120) * 1000000000^2 < (11180339887 * mi + 5236067977)^2 := by
      have hdiff : (11180339887 * mi + 5236067977)^2 - (5 * B^2 + 8120) * 1000000000^2 =
          (-11156827231 : ℤ) * mi^2 + 67082039308592997198 * mi + (-8097583592140235127471 : ℤ) := by dsimp [B]; ring
      have hquad : 0 < (-11156827231 : ℤ) * mi^2 + 67082039308592997198 * mi + (-8097583592140235127471 : ℤ) := by
        have h1 : (-11156827231 : ℤ) * 25000 * mi ≤ (-11156827231 : ℤ) * mi^2 := by nlinarith only [hmi_lo, hmi_hi]
        linarith only [h1, hmi_lo]
      linarith
    have hsq2 : (1000000000 * a_neg)^2 < (1000000000 * (a0 + 4))^2 := by
      have h1 : 11180339887 * mi + 5236067977 < 1000000000 * (a0 + 4) := by omega
      have h2 : (11180339887 * mi + 5236067977)^2 < (1000000000 * (a0 + 4))^2 := by
        nlinarith only [h1, hmi_lo]
      have h3 : (1000000000 * a_neg)^2 = (5 * B^2 + D) * 1000000000^2 := by dsimp [a_neg, D]; ring
      nlinarith only [h2, hsq1, h3, hDlt]
    have ha04 : 0 < a0 + 4 := by dsimp [a0]; omega
    have : 1000000000 * a_neg < 1000000000 * (a0 + 4) := by nlinarith only [hsq2, ha_pos, ha04]
    omega
  have hchkA : checkA m a_neg = true := by
    unfold checkM at hchkM
    simp only [Bool.and_eq_true] at hchkM
    have hcases : a_neg = a0 + 1 ∨ a_neg = a0 + 2 ∨ a_neg = a0 + 3 := by omega
    rcases hcases with h | h | h <;> rw [h]
    · exact hchkM.1.1
    · exact hchkM.1.2
    · exact hchkM.2
  have hmod10 : (15 * mi + 15 - a_neg) % 10 = 0 := by
    have : 15 * mi + 15 - a_neg = 10 * ti := by dsimp [a_neg, A]; ring
    rw [this]; omega
  have hdiv10 : (15 * mi + 15 - a_neg) / 10 = ti := by
    have : 15 * mi + 15 - a_neg = 10 * ti := by dsimp [a_neg, A]; ring
    rw [this]; omega
  have hDa : a_neg * a_neg - 5 * B * B = D := by dsimp [a_neg, D]; ring
  have hinBr : inBracket mi ti = true := by
    unfold inBracket
    have hu_gt : ¬ (mi - 2 * (ti - 1) + 1 ≤ 0) := by dsimp [mi, ti]; omega
    rw [if_neg hu_gt]
    have hnotlt : ¬ (((mi - (ti - 1) + 1) * (mi - 2 * (ti - 1) + 1)^2 * (mi - 2 * (ti - 1) + 1 + 2)^2 * (mi - 2 * (ti - 1) + 1 + 4)
        - (ti - 1) * (mi + 1) * (mi - 2 * (ti - 1) + 1) * (mi - 2 * (ti - 1) + 1 + 2) * (mi - 2 * (ti - 1) + 1 + 4)
        + (ti - 1) * (mi + 1) * ((mi - 2 * (ti - 1) + 1)^2 + 6 * (mi - 2 * (ti - 1) + 1) * (ti - 1) + 8 * (ti - 1))) * ti * (ti + 1) <
        (mi - ti) * (mi - ti + 1) * ((mi - 2 * (ti - 1) + 1)^3 * (mi - 2 * (ti - 1) + 1 + 2)^2 * (mi - 2 * (ti - 1) + 1 + 4))) := by
      linarith
    rw [if_neg hnotlt]
    exact decide_eq_true (by linarith)
  have hex : isExceptional mi ti = true := by
    unfold checkA at hchkA
    change (if (15 * mi + 15 - a_neg) % 10 == 0 then
      let B' : ℤ := 5 * mi + 1
      let D' : ℤ := a_neg * a_neg - 5 * B' * B'
      if 0 < D' && D' < 8120 && D' % 100 == 20 then
        let t' : ℤ := (15 * mi + 15 - a_neg) / 10
        !inBracket mi t' || isExceptional mi t'
      else true
    else true) = true at hchkA
    simp only [hmod10, beq_self_eq_true, ↓reduceIte] at hchkA
    have hDcond : (0 < D && D < 8120 && D % 100 == 20) = true := by
      simp [hDpos, hDlt, hDmod]
    rw [show a_neg * a_neg - 5 * (5 * mi + 1) * (5 * mi + 1) = D from hDa] at hchkA
    rw [hDcond, if_pos rfl, hdiv10, hinBr] at hchkA
    simpa using hchkA
  have hcases : (m = 332 ∧ t = 128) ∨ (m = 455 ∧ t = 175) ∨ (m = 1489 ∧ t = 570) ∨
      (m = 2887 ∧ t = 1104) ∨ (m = 3730 ∧ t = 1426) ∨ (m = 8000 ∧ t = 3057) := by
    unfold isExceptional at hex
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
    rcases hex with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
      [left; (right; left); (right; right; left); (right; right; right; left);
       (right; right; right; right; left); (right; right; right; right; right)] <;>
      exact ⟨by dsimp [mi] at h1; omega, by dsimp [ti] at h2; omega⟩
  exact kill_all_six m t hcases hS0_lo hS0_hi

end Mse4815847H3R1H2Proof

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1.H2 := by
  intro n hn _ a b d ha hb _ _ _ _ _ hq _ _ h5
  exact Mse4815847H3R1H2Proof.excluded_high_slope n hn a b d ha hb hq h5
