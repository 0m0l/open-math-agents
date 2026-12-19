import OMAReductions.R_arxiv_2602_07563_R1
import Mathlib

/-!
Algebraic zero-freeness of Wästlund's recursion `(41)` at `k = 4` (`arxiv-2602.07563.R1.H2`).
Eliminating the 10-entry division-free table yields `D * L 4 4 = m_4 * n_4 * P4(m, n, z)`
where `P4 = PJ4 - z^2 * Q4` is symmetric in `m, n`. For all `(m, n)` outside `{(4,4), (4,5), (5,4)}`,
a 4-term Euclidean decomposition of `Q4` against the factors of `PJ4` reduces `‖P4 / PJ4 - 1‖ < 1`
to positive polynomials in `(m - 5, n - 5)` (or `n - 6` when `m = 4`). The two concrete cases
`(4, 4)` and `(4, 5)` are closed directly by explicit Gaussian-rational root approximations.
-/

namespace OMA.P_arxiv_2602_07563_R1_H2

open Complex OMA.R_arxiv_2602_07563_R1

noncomputable section

private def P4 (m n z : ℂ) : ℂ :=
  (m * n - 3 * z) * ((m - 1) * n - 2 * z) * (m * (n - 1) - 2 * z) *
    ((m - 2) * n - z) * ((m - 1) * (n - 1) - z) * (m * (n - 2) - z) -
  z ^ 2 *
    ((6 * m ^ 3 * n ^ 3 - 13 * m ^ 3 * n ^ 2 + 8 * m ^ 3 * n -
      13 * m ^ 2 * n ^ 3 + 24 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n +
      8 * m * n ^ 3 - 14 * m * n ^ 2 + 8 * m * n) +
     (-28 * m ^ 2 * n ^ 2 + 37 * m ^ 2 * n - 12 * m ^ 2 +
      37 * m * n ^ 2 - 17 * m * n - 4 * m - 12 * n ^ 2 - 4 * n + 8) * z +
     (44 * m * n - 28 * m - 28 * n - 8) * z ^ 2 - 22 * z ^ 3)

private lemma P4_symm (m n z : ℂ) : P4 m n z = P4 n m z := by
  unfold P4; ring

private def q21 (m n z : ℂ) : ℂ :=
    (2 * m ^ 2 * n - 4 * m ^ 2 - m * n + 2 * m) +
    (-2 * m) * z

private def q31 (m n z : ℂ) : ℂ :=
    (3 * m ^ 3 * n ^ 2 - 9 * m ^ 3 * n + 6 * m ^ 3 - 3 * m ^ 2 * n ^ 2 + 9 * m ^ 2 * n - 6 * m ^ 2 + m * n ^ 2 - 3 * m * n + 2 * m) +
    (-9 * m ^ 2 * n + 15 * m ^ 2 + 4 * m * n - 7 * m) * z +
    (6 * m) * z ^ 2

private def q32_0 (m n : ℂ) : ℂ :=
  3 * m ^ 5 * n ^ 3 - 12 * m ^ 5 * n ^ 2 + 15 * m ^ 5 * n - 6 * m ^ 5 - 9 * m ^ 4 * n ^ 3 + 36 * m ^ 4 * n ^ 2 - 45 * m ^ 4 * n + 18 * m ^ 4 + 8 * m ^ 3 * n ^ 3 - 32 * m ^ 3 * n ^ 2 + 40 * m ^ 3 * n - 16 * m ^ 3 - 2 * m ^ 2 * n ^ 3 + 8 * m ^ 2 * n ^ 2 - 10 * m ^ 2 * n + 4 * m ^ 2
private def q32_1 (m n : ℂ) : ℂ :=
  -12 * m ^ 4 * n ^ 2 + 33 * m ^ 4 * n - 21 * m ^ 4 + 29 * m ^ 3 * n ^ 2 - 79 * m ^ 3 * n + 50 * m ^ 3 - 19 * m ^ 2 * n ^ 2 + 52 * m ^ 2 * n - 33 * m ^ 2 + 2 * m * n ^ 2 - 6 * m * n + 4 * m
private def q32_2 (m n : ℂ) : ℂ :=
  15 * m ^ 3 * n - 21 * m ^ 3 - 26 * m ^ 2 * n + 32 * m ^ 2 + 11 * m * n - 11 * m
private def q32_3 (m _n : ℂ) : ℂ := -6 * m ^ 2 + 6 * m

private def q32 (m n z : ℂ) : ℂ :=
  q32_0 m n + q32_1 m n * z + q32_2 m n * z ^ 2 + q32_3 m n * z ^ 3

private def q41 (m n z : ℂ) : ℂ :=
    (4 * m ^ 4 * n ^ 3 - 12 * m ^ 4 * n ^ 2 + 8 * m ^ 4 * n - 6 * m ^ 3 * n ^ 3 + 18 * m ^ 3 * n ^ 2 - 12 * m ^ 3 * n + 4 * m ^ 2 * n ^ 3 - 12 * m ^ 2 * n ^ 2 + 8 * m ^ 2 * n - m * n ^ 3 + 3 * m * n ^ 2 - 2 * m * n) +
    (-24 * m ^ 3 * n ^ 2 + 56 * m ^ 3 * n - 24 * m ^ 3 + 22 * m ^ 2 * n ^ 2 - 53 * m ^ 2 * n + 24 * m ^ 2 - 7 * m * n ^ 2 + 17 * m * n - 8 * m) * z +
    (44 * m ^ 2 * n - 60 * m ^ 2 - 18 * m * n + 28 * m) * z ^ 2 +
    (-24 * m) * z ^ 3

private def q42_0 (m n : ℂ) : ℂ :=
  6 * m ^ 7 * n ^ 5 - 24 * m ^ 7 * n ^ 4 + 30 * m ^ 7 * n ^ 3 - 12 * m ^ 7 * n ^ 2 - 30 * m ^ 6 * n ^ 5 + 120 * m ^ 6 * n ^ 4 - 150 * m ^ 6 * n ^ 3 + 60 * m ^ 6 * n ^ 2 + 57 * m ^ 5 * n ^ 5 - 228 * m ^ 5 * n ^ 4 + 285 * m ^ 5 * n ^ 3 - 114 * m ^ 5 * n ^ 2 - 51 * m ^ 4 * n ^ 5 + 204 * m ^ 4 * n ^ 4 - 255 * m ^ 4 * n ^ 3 + 102 * m ^ 4 * n ^ 2 + 22 * m ^ 3 * n ^ 5 - 88 * m ^ 3 * n ^ 4 + 110 * m ^ 3 * n ^ 3 - 44 * m ^ 3 * n ^ 2 - 4 * m ^ 2 * n ^ 5 + 16 * m ^ 2 * n ^ 4 - 20 * m ^ 2 * n ^ 3 + 8 * m ^ 2 * n ^ 2
private def q42_1 (m n : ℂ) : ℂ :=
  -54 * m ^ 6 * n ^ 4 + 186 * m ^ 6 * n ^ 3 - 192 * m ^ 6 * n ^ 2 + 60 * m ^ 6 * n + 228 * m ^ 5 * n ^ 4 - 783 * m ^ 5 * n ^ 3 + 807 * m ^ 5 * n ^ 2 - 252 * m ^ 5 * n - 351 * m ^ 4 * n ^ 4 + 1206 * m ^ 4 * n ^ 3 - 1245 * m ^ 4 * n ^ 2 + 390 * m ^ 4 * n + 233 * m ^ 3 * n ^ 4 - 809 * m ^ 3 * n ^ 3 + 846 * m ^ 3 * n ^ 2 - 270 * m ^ 3 * n - 60 * m ^ 2 * n ^ 4 + 216 * m ^ 2 * n ^ 3 - 236 * m ^ 2 * n ^ 2 + 80 * m ^ 2 * n + 4 * m * n ^ 4 - 16 * m * n ^ 3 + 20 * m * n ^ 2 - 8 * m * n
private def q42_2 (m n : ℂ) : ℂ :=
  186 * m ^ 5 * n ^ 3 - 516 * m ^ 5 * n ^ 2 + 390 * m ^ 5 * n - 72 * m ^ 5 - 636 * m ^ 4 * n ^ 3 + 1731 * m ^ 4 * n ^ 2 - 1278 * m ^ 4 * n + 216 * m ^ 4 + 748 * m ^ 3 * n ^ 3 - 1993 * m ^ 3 * n ^ 2 + 1410 * m ^ 3 * n - 192 * m ^ 3 - 336 * m ^ 2 * n ^ 3 + 888 * m ^ 2 * n ^ 2 - 594 * m ^ 2 * n + 48 * m ^ 2 + 38 * m * n ^ 3 - 110 * m * n ^ 2 + 72 * m * n
private def q42_3 (m n : ℂ) : ℂ :=
  -306 * m ^ 4 * n ^ 2 + 606 * m ^ 4 * n - 252 * m ^ 4 + 798 * m ^ 3 * n ^ 2 - 1494 * m ^ 3 * n + 600 * m ^ 3 - 646 * m ^ 2 * n ^ 2 + 1102 * m ^ 2 * n - 396 * m ^ 2 + 154 * m * n ^ 2 - 214 * m * n + 48 * m
private def q42_4 (m n : ℂ) : ℂ :=
  240 * m ^ 3 * n - 252 * m ^ 3 - 432 * m ^ 2 * n + 384 * m ^ 2 + 192 * m * n - 132 * m
private def q42_5 (m _n : ℂ) : ℂ := -72 * m ^ 2 + 72 * m

private def q42 (m n z : ℂ) : ℂ :=
  q42_0 m n + q42_1 m n * z + q42_2 m n * z ^ 2 + q42_3 m n * z ^ 3 +
  q42_4 m n * z ^ 4 + q42_5 m n * z ^ 5

private def q43_0 (m n : ℂ) : ℂ :=
  4 * m ^ 9 * n ^ 6 - 16 * m ^ 9 * n ^ 5 + 20 * m ^ 9 * n ^ 4 - 8 * m ^ 9 * n ^ 3 - 34 * m ^ 8 * n ^ 6 + 136 * m ^ 8 * n ^ 5 - 170 * m ^ 8 * n ^ 4 + 68 * m ^ 8 * n ^ 3 + 114 * m ^ 7 * n ^ 6 - 456 * m ^ 7 * n ^ 5 + 570 * m ^ 7 * n ^ 4 - 228 * m ^ 7 * n ^ 3 - 192 * m ^ 6 * n ^ 6 + 768 * m ^ 6 * n ^ 5 - 960 * m ^ 6 * n ^ 4 + 384 * m ^ 6 * n ^ 3 + 170 * m ^ 5 * n ^ 6 - 680 * m ^ 5 * n ^ 5 + 850 * m ^ 5 * n ^ 4 - 340 * m ^ 5 * n ^ 3 - 74 * m ^ 4 * n ^ 6 + 296 * m ^ 4 * n ^ 5 - 370 * m ^ 4 * n ^ 4 + 148 * m ^ 4 * n ^ 3 + 12 * m ^ 3 * n ^ 6 - 48 * m ^ 3 * n ^ 5 + 60 * m ^ 3 * n ^ 4 - 24 * m ^ 3 * n ^ 3
private def q43_1 (m n : ℂ) : ℂ :=
  -40 * m ^ 8 * n ^ 5 + 140 * m ^ 8 * n ^ 4 - 148 * m ^ 8 * n ^ 3 + 48 * m ^ 8 * n ^ 2 + 310 * m ^ 7 * n ^ 5 - 1079 * m ^ 7 * n ^ 4 + 1133 * m ^ 7 * n ^ 3 - 364 * m ^ 7 * n ^ 2 - 933 * m ^ 6 * n ^ 5 + 3232 * m ^ 6 * n ^ 4 - 3375 * m ^ 6 * n ^ 3 + 1076 * m ^ 6 * n ^ 2 + 1378 * m ^ 5 * n ^ 5 - 4757 * m ^ 5 * n ^ 4 + 4947 * m ^ 5 * n ^ 3 - 1568 * m ^ 5 * n ^ 2 - 1031 * m ^ 4 * n ^ 5 + 3558 * m ^ 4 * n ^ 4 - 3695 * m ^ 4 * n ^ 3 + 1168 * m ^ 4 * n ^ 2 + 352 * m ^ 3 * n ^ 5 - 1226 * m ^ 3 * n ^ 4 + 1282 * m ^ 3 * n ^ 3 - 408 * m ^ 3 * n ^ 2 - 36 * m ^ 2 * n ^ 5 + 132 * m ^ 2 * n ^ 4 - 144 * m ^ 2 * n ^ 3 + 48 * m ^ 2 * n ^ 2
private def q43_2 (m n : ℂ) : ℂ :=
  160 * m ^ 7 * n ^ 4 - 468 * m ^ 7 * n ^ 3 + 388 * m ^ 7 * n ^ 2 - 88 * m ^ 7 * n - 1108 * m ^ 6 * n ^ 4 + 3170 * m ^ 6 * n ^ 3 - 2545 * m ^ 6 * n ^ 2 + 536 * m ^ 6 * n + 2918 * m ^ 5 * n ^ 4 - 8144 * m ^ 5 * n ^ 3 + 6300 * m ^ 5 * n ^ 2 - 1196 * m ^ 5 * n - 3649 * m ^ 4 * n ^ 4 + 9873 * m ^ 4 * n ^ 3 - 7247 * m ^ 4 * n ^ 2 + 1136 * m ^ 4 * n + 2193 * m ^ 3 * n ^ 4 - 5677 * m ^ 3 * n ^ 3 + 3776 * m ^ 3 * n ^ 2 - 324 * m ^ 3 * n - 538 * m ^ 2 * n ^ 4 + 1294 * m ^ 2 * n ^ 3 - 648 * m ^ 2 * n ^ 2 - 112 * m ^ 2 * n + 24 * m * n ^ 4 - 48 * m * n ^ 3 - 24 * m * n ^ 2 + 48 * m * n
private def q43_3 (m n : ℂ) : ℂ :=
  -328 * m ^ 6 * n ^ 3 + 748 * m ^ 6 * n ^ 2 - 428 * m ^ 6 * n + 48 * m ^ 6 + 1978 * m ^ 5 * n ^ 3 - 4269 * m ^ 5 * n ^ 2 + 2254 * m ^ 5 * n - 192 * m ^ 5 - 4399 * m ^ 4 * n ^ 3 + 8866 * m ^ 4 * n ^ 2 - 4272 * m ^ 4 * n + 240 * m ^ 4 + 4401 * m ^ 3 * n ^ 3 - 8033 * m ^ 3 * n ^ 2 + 3434 * m ^ 3 * n - 96 * m ^ 3 - 1912 * m ^ 2 * n ^ 3 + 2884 * m ^ 2 * n ^ 2 - 940 * m ^ 2 * n + 260 * m * n ^ 3 - 196 * m * n ^ 2 - 48 * m * n
private def q43_4 (m n : ℂ) : ℂ :=
  364 * m ^ 5 * n ^ 2 - 572 * m ^ 5 * n + 168 * m ^ 5 - 1846 * m ^ 4 * n ^ 2 + 2570 * m ^ 4 * n - 624 * m ^ 4 + 3280 * m ^ 3 * n ^ 2 - 3840 * m ^ 3 * n + 696 * m ^ 3 - 2378 * m ^ 2 * n ^ 2 + 2110 * m ^ 2 * n - 240 * m ^ 2 + 580 * m * n ^ 2 - 268 * m * n
private def q43_5 (m n : ℂ) : ℂ :=
  -208 * m ^ 4 * n + 168 * m ^ 4 + 844 * m ^ 3 * n - 528 * m ^ 3 - 1076 * m ^ 2 * n + 408 * m ^ 2 + 440 * m * n - 48 * m
private def q43_6 (m _n : ℂ) : ℂ := 48 * m ^ 3 - 144 * m ^ 2 + 96 * m

private def q43 (m n z : ℂ) : ℂ :=
  q43_0 m n + q43_1 m n * z + q43_2 m n * z ^ 2 + q43_3 m n * z ^ 3 +
  q43_4 m n * z ^ 4 + q43_5 m n * z ^ 5 + q43_6 m n * z ^ 6

private def q33_0 (m n : ℂ) : ℂ :=
  m ^ 6 * n ^ 3 - 4 * m ^ 6 * n ^ 2 + 5 * m ^ 6 * n - 2 * m ^ 6 - 4 * m ^ 5 * n ^ 3 + 16 * m ^ 5 * n ^ 2 - 20 * m ^ 5 * n + 8 * m ^ 5 + 5 * m ^ 4 * n ^ 3 - 20 * m ^ 4 * n ^ 2 + 25 * m ^ 4 * n - 10 * m ^ 4 - 2 * m ^ 3 * n ^ 3 + 8 * m ^ 3 * n ^ 2 - 10 * m ^ 3 * n + 4 * m ^ 3
private def q33_1 (m n : ℂ) : ℂ :=
  -4 * m ^ 5 * n ^ 2 + 11 * m ^ 5 * n - 7 * m ^ 5 + 15 * m ^ 4 * n ^ 2 - 41 * m ^ 4 * n + 26 * m ^ 4 - 17 * m ^ 3 * n ^ 2 + 46 * m ^ 3 * n - 29 * m ^ 3 + 6 * m ^ 2 * n ^ 2 - 16 * m ^ 2 * n + 10 * m ^ 2
private def q33_2 (m n : ℂ) : ℂ :=
  5 * m ^ 4 * n - 7 * m ^ 4 - 17 * m ^ 3 * n + 22 * m ^ 3 + 16 * m ^ 2 * n - 17 * m ^ 2 - 4 * m * n + 2 * m
private def q33_3 (m _n : ℂ) : ℂ := -2 * m ^ 3 + 6 * m ^ 2 - 4 * m

private lemma q33_expand (m n z : ℂ) :
    m * (m - 1) * (m - 2) * ((m * (n - 1) - 2 * z) * ((m - 1) * (n - 1) - z) *
      (m * (n - 2) - z) - z ^ 2) =
    q33_0 m n + q33_1 m n * z + q33_2 m n * z ^ 2 + q33_3 m n * z ^ 3 := by
  simp only [q33_0, q33_1, q33_2, q33_3]; ring

private def P4_0 (m n : ℂ) : ℂ :=
  m ^ 6 * n ^ 6 - 4 * m ^ 6 * n ^ 5 + 5 * m ^ 6 * n ^ 4 - 2 * m ^ 6 * n ^ 3 - 4 * m ^ 5 * n ^ 6 + 16 * m ^ 5 * n ^ 5 - 20 * m ^ 5 * n ^ 4 + 8 * m ^ 5 * n ^ 3 + 5 * m ^ 4 * n ^ 6 - 20 * m ^ 4 * n ^ 5 + 25 * m ^ 4 * n ^ 4 - 10 * m ^ 4 * n ^ 3 - 2 * m ^ 3 * n ^ 6 + 8 * m ^ 3 * n ^ 5 - 10 * m ^ 3 * n ^ 4 + 4 * m ^ 3 * n ^ 3
private def P4_1 (m n : ℂ) : ℂ :=
  -10 * m ^ 5 * n ^ 5 + 35 * m ^ 5 * n ^ 4 - 37 * m ^ 5 * n ^ 3 + 12 * m ^ 5 * n ^ 2 + 35 * m ^ 4 * n ^ 5 - 121 * m ^ 4 * n ^ 4 + 126 * m ^ 4 * n ^ 3 - 40 * m ^ 4 * n ^ 2 - 37 * m ^ 3 * n ^ 5 + 126 * m ^ 3 * n ^ 4 - 129 * m ^ 3 * n ^ 3 + 40 * m ^ 3 * n ^ 2 + 12 * m ^ 2 * n ^ 5 - 40 * m ^ 2 * n ^ 4 + 40 * m ^ 2 * n ^ 3 - 12 * m ^ 2 * n ^ 2
private def P4_2 (m n : ℂ) : ℂ :=
  40 * m ^ 4 * n ^ 4 - 117 * m ^ 4 * n ^ 3 + 97 * m ^ 4 * n ^ 2 - 22 * m ^ 4 * n - 117 * m ^ 3 * n ^ 4 + 323 * m ^ 3 * n ^ 3 - 245 * m ^ 3 * n ^ 2 + 44 * m ^ 3 * n + 97 * m ^ 2 * n ^ 4 - 245 * m ^ 2 * n ^ 3 + 163 * m ^ 2 * n ^ 2 - 16 * m ^ 2 * n - 22 * m * n ^ 4 + 44 * m * n ^ 3 - 16 * m * n ^ 2 - 8 * m * n
private def P4_3 (m n : ℂ) : ℂ :=
  -82 * m ^ 3 * n ^ 3 + 187 * m ^ 3 * n ^ 2 - 107 * m ^ 3 * n + 12 * m ^ 3 + 187 * m ^ 2 * n ^ 3 - 359 * m ^ 2 * n ^ 2 + 153 * m ^ 2 * n - 107 * m * n ^ 3 + 153 * m * n ^ 2 - 58 * m * n + 4 * m + 12 * n ^ 3 + 4 * n - 8
private def P4_4 (m n : ℂ) : ℂ :=
  91 * m ^ 2 * n ^ 2 - 143 * m ^ 2 * n + 42 * m ^ 2 - 143 * m * n ^ 2 + 131 * m * n - 2 * m + 42 * n ^ 2 - 2 * n + 8
private def P4_5 (m n : ℂ) : ℂ := -52 * m * n + 42 * m + 42 * n + 10

private lemma P4_expand (m n z : ℂ) :
    P4 m n z = P4_0 m n + P4_1 m n * z + P4_2 m n * z ^ 2 + P4_3 m n * z ^ 3 +
      P4_4 m n * z ^ 4 + P4_5 m n * z ^ 5 + 12 * z ^ 6 := by
  simp only [P4, P4_0, P4_1, P4_2, P4_3, P4_4, P4_5]; ring

private lemma q42_step (m n z : ℂ) :
    (m * n - 4 * z) * ((m - 1) * n - 3 * z) * q32 m n z +
      3 * (m - 2) * z * ((m - 2) * (n - 1) - z) * q41 m n z +
      (m - 2) * ((m - 2) * (n - 1) - z) * (m * n - 4 * z) * ((m - 1) * n - 3 * z) * q31 m n z =
    q42 m n z := by
  simp only [q31, q32, q32_0, q32_1, q32_2, q32_3, q41, q42,
    q42_0, q42_1, q42_2, q42_3, q42_4, q42_5]; ring

private lemma q43_step (m n z : ℂ) :
    (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) *
      (m * (m - 1) * (m - 2) * ((m * (n - 1) - 2 * z) * ((m - 1) * (n - 1) - z) *
        (m * (n - 2) - z) - z ^ 2)) +
      2 * (m - 3) * z * q42 m n z +
      (m - 3) * (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) * q32 m n z =
    q43 m n z := by
  rw [q33_expand]
  let D0 : ℂ := m ^ 3 * n ^ 3 - 3 * m ^ 2 * n ^ 3 + 2 * m * n ^ 3
  let D1 : ℂ := -9 * m ^ 2 * n ^ 2 + 20 * m * n ^ 2 - 8 * n ^ 2
  let D2 : ℂ := 26 * m * n - 32 * n
  have hD : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) =
      D0 + D1 * z + D2 * z ^ 2 - 24 * z ^ 3 := by dsimp [D0, D1, D2]; ring
  rw [show (m - 3) * (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) =
      (m - 3) * ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z)) by ring]
  rw [hD]
  simp only [q32, q42, q43]
  have c0 : D0 * (q33_0 m n + (m - 3) * q32_0 m n) = q43_0 m n := by
    dsimp [D0, q33_0, q32_0, q43_0]; ring
  have c1 : D0 * (q33_1 m n + (m - 3) * q32_1 m n) + D1 * (q33_0 m n + (m - 3) * q32_0 m n) +
      2 * (m - 3) * q42_0 m n = q43_1 m n := by
    dsimp [D0, D1, q33_0, q33_1, q32_0, q32_1, q42_0, q43_1]; ring
  have c2 : D0 * (q33_2 m n + (m - 3) * q32_2 m n) + D1 * (q33_1 m n + (m - 3) * q32_1 m n) +
      D2 * (q33_0 m n + (m - 3) * q32_0 m n) + 2 * (m - 3) * q42_1 m n = q43_2 m n := by
    dsimp [D0, D1, D2, q33_0, q33_1, q33_2, q32_0, q32_1, q32_2, q42_1, q43_2]; ring
  have c3 : D0 * (q33_3 m n + (m - 3) * q32_3 m n) + D1 * (q33_2 m n + (m - 3) * q32_2 m n) +
      D2 * (q33_1 m n + (m - 3) * q32_1 m n) - 24 * (q33_0 m n + (m - 3) * q32_0 m n) +
      2 * (m - 3) * q42_2 m n = q43_3 m n := by
    dsimp [D0, D1, D2, q33_0, q33_1, q33_2, q33_3, q32_0, q32_1, q32_2, q32_3, q42_2, q43_3]; ring
  have c4 : D1 * (q33_3 m n + (m - 3) * q32_3 m n) + D2 * (q33_2 m n + (m - 3) * q32_2 m n) -
      24 * (q33_1 m n + (m - 3) * q32_1 m n) + 2 * (m - 3) * q42_3 m n = q43_4 m n := by
    dsimp [D1, D2, q33_1, q33_2, q33_3, q32_1, q32_2, q32_3, q42_3, q43_4]; ring
  have c5 : D2 * (q33_3 m n + (m - 3) * q32_3 m n) - 24 * (q33_2 m n + (m - 3) * q32_2 m n) +
      2 * (m - 3) * q42_4 m n = q43_5 m n := by
    dsimp [D2, q33_2, q33_3, q32_2, q32_3, q42_4, q43_5]; ring
  have c6 : -24 * (q33_3 m n + (m - 3) * q32_3 m n) + 2 * (m - 3) * q42_5 m n = q43_6 m n := by
    dsimp [q33_3, q32_3, q42_5, q43_6]; ring
  linear_combination c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6

private lemma q44_step (m n z : ℂ) :
    z * q43 m n z +
      (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 3) * n - z) *
        (m * (m - 1) * (m - 2) * ((m * (n - 1) - 2 * z) * ((m - 1) * (n - 1) - z) *
          (m * (n - 2) - z) - z ^ 2)) =
    n * (m * (m - 1) * (m - 2) * (m - 3) * P4 m n z) := by
  rw [q33_expand, P4_expand]
  let E0 : ℂ := m ^ 4 * n ^ 4 - 6 * m ^ 3 * n ^ 4 + 11 * m ^ 2 * n ^ 4 - 6 * m * n ^ 4
  let E1 : ℂ := -10 * m ^ 3 * n ^ 3 + 50 * m ^ 2 * n ^ 3 - 70 * m * n ^ 3 + 24 * n ^ 3
  let E2 : ℂ := 35 * m ^ 2 * n ^ 2 - 130 * m * n ^ 2 + 104 * n ^ 2
  let E3 : ℂ := -50 * m * n + 104 * n
  let F : ℂ := n * (m * (m - 1) * (m - 2) * (m - 3))
  have hE : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 3) * n - z) =
      E0 + E1 * z + E2 * z ^ 2 + E3 * z ^ 3 + 24 * z ^ 4 := by dsimp [E0, E1, E2, E3]; ring
  rw [hE]
  simp only [q43]
  have c0 : E0 * q33_0 m n = F * P4_0 m n := by dsimp [E0, F, q33_0, P4_0]; ring
  have c1 : q43_0 m n + E0 * q33_1 m n + E1 * q33_0 m n = F * P4_1 m n := by
    dsimp [E0, E1, F, q43_0, q33_0, q33_1, P4_1]; ring
  have c2 : q43_1 m n + E0 * q33_2 m n + E1 * q33_1 m n + E2 * q33_0 m n = F * P4_2 m n := by
    dsimp [E0, E1, E2, F, q43_1, q33_0, q33_1, q33_2, P4_2]; ring
  have c3 : q43_2 m n + E0 * q33_3 m n + E1 * q33_2 m n + E2 * q33_1 m n + E3 * q33_0 m n =
      F * P4_3 m n := by
    dsimp [E0, E1, E2, E3, F, q43_2, q33_0, q33_1, q33_2, q33_3, P4_3]; ring
  have c4 : q43_3 m n + E1 * q33_3 m n + E2 * q33_2 m n + E3 * q33_1 m n + 24 * q33_0 m n =
      F * P4_4 m n := by
    dsimp [E1, E2, E3, F, q43_3, q33_0, q33_1, q33_2, q33_3, P4_4]; ring
  have c5 : q43_4 m n + E2 * q33_3 m n + E3 * q33_2 m n + 24 * q33_1 m n = F * P4_5 m n := by
    dsimp [E2, E3, F, q43_4, q33_1, q33_2, q33_3, P4_5]; ring
  have c6 : q43_5 m n + E3 * q33_3 m n + 24 * q33_2 m n = F * 12 := by
    dsimp [E3, F, q43_5, q33_2, q33_3]; ring
  have c7 : q43_6 m n + 24 * q33_3 m n = 0 := by
    dsimp [q43_6, q33_3]; ring
  have hRHS : n * (m * (m - 1) * (m - 2) * (m - 3) * (P4_0 m n + P4_1 m n * z + P4_2 m n * z ^ 2 +
      P4_3 m n * z ^ 3 + P4_4 m n * z ^ 4 + P4_5 m n * z ^ 5 + 12 * z ^ 6)) =
      F * P4_0 m n + F * P4_1 m n * z + F * P4_2 m n * z ^ 2 + F * P4_3 m n * z ^ 3 +
      F * P4_4 m n * z ^ 4 + F * P4_5 m n * z ^ 5 + F * 12 * z ^ 6 := by
    dsimp [F]; ring
  rw [hRHS]
  linear_combination c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 +
    c6 * z ^ 6 + c7 * z ^ 7

private lemma P4_elim {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (z : ℂ) (L : ℕ → ℕ → ℂ)
    (h00 : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
        ((n - 4 + i : ℕ) : ℂ) * L (i - 1) j +
          if j = 0 then 0
          else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
            ((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (j - 1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      ((n - 4 + i : ℕ) : ℂ) * L i i =
        z * L i (i - 1) + ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) :
    let d10 : ℂ := (m : ℂ) * ((n : ℂ) - 3) - z
    let d20 : ℂ := (m : ℂ) * ((n : ℂ) - 2) - 2 * z
    let d21 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 2) - z
    let d30 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - 3 * z
    let d31 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 1) - 2 * z
    let d32 : ℂ := ((m : ℂ) - 2) * ((n : ℂ) - 1) - z
    let d40 : ℂ := (m : ℂ) * (n : ℂ) - 4 * z
    let d41 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - 3 * z
    let d42 : ℂ := ((m : ℂ) - 2) * (n : ℂ) - 2 * z
    let d43 : ℂ := ((m : ℂ) - 3) * (n : ℂ) - z
    d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * L 4 4 =
      (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((m : ℂ) - 3) *
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * P4 (m : ℂ) (n : ℂ) z := by
  intro d10 d20 d21 d30 d31 d32 d40 d41 d42 d43
  have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hm2 : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp
  have hm3 : ((m - 3 : ℕ) : ℂ) = (m : ℂ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ m)]; simp
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hn2 : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
  have hn3 : ((n - 3 : ℕ) : ℂ) = (n : ℂ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; simp
  have hn41 : n - 4 + 1 = n - 3 := by omega
  have hn42 : n - 4 + 2 = n - 2 := by omega
  have hn43 : n - 4 + 3 = n - 1 := by omega
  have hn44 : n - 4 + 4 = n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := by rw [← hn1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n : ℂ) - 2 ≠ 0 := by rw [← hn2]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn3_ne : (n : ℂ) - 3 ≠ 0 := by rw [← hn3]; exact Nat.cast_ne_zero.mpr (by omega)
  have e10 : d10 * L 1 0 = (n : ℂ) - 3 := by
    have h := hoff 1 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d10, h00, hn41, hn3] using h
  have e11 : ((n : ℂ) - 3) * L 1 1 = z * L 1 0 + ((n : ℂ) - 3) := by
    have h := hdiag 1 (by norm_num) (by norm_num)
    simpa [h00, hn41, hn3] using h
  have e20 : d20 * L 2 0 = ((n : ℂ) - 2) * L 1 0 := by
    have h := hoff 2 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d20, hn42, hn2] using h
  have e21 : d21 * L 2 1 =
      ((n : ℂ) - 2) * L 1 1 + (2 * ((m : ℂ) - 1) * z * L 2 0 + ((m : ℂ) - 1) * ((n : ℂ) - 2) * L 1 0) := by
    have h := hoff 2 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [d21, hn42, hn2, hm1] using h
  have e22 : ((n : ℂ) - 2) * L 2 2 = z * L 2 1 + ((n : ℂ) - 2) * L 1 1 := by
    have h := hdiag 2 (by norm_num) (by norm_num)
    simpa [hn42, hn2] using h
  have e30 : d30 * L 3 0 = ((n : ℂ) - 1) * L 2 0 := by
    have h := hoff 3 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d30, hn43, hn1] using h
  have e31 : d31 * L 3 1 =
      ((n : ℂ) - 1) * L 2 1 + (3 * ((m : ℂ) - 1) * z * L 3 0 + ((m : ℂ) - 1) * ((n : ℂ) - 1) * L 2 0) := by
    have h := hoff 3 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [d31, hn43, hn1, hm1] using h
  have e32 : d32 * L 3 2 =
      ((n : ℂ) - 1) * L 2 2 + (2 * ((m : ℂ) - 2) * z * L 3 1 + ((m : ℂ) - 2) * ((n : ℂ) - 1) * L 2 1) := by
    have h := hoff 3 (by norm_num) (by norm_num) 2 (by norm_num)
    simpa [d32, hn43, hn1, hm2] using h
  have e33 : ((n : ℂ) - 1) * L 3 3 = z * L 3 2 + ((n : ℂ) - 1) * L 2 2 := by
    have h := hdiag 3 (by norm_num) (by norm_num)
    simpa [hn43, hn1] using h
  have e40 : d40 * L 4 0 = (n : ℂ) * L 3 0 := by
    have h := hoff 4 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d40, hn44] using h
  have e41 : d41 * L 4 1 =
      (n : ℂ) * L 3 1 + (4 * ((m : ℂ) - 1) * z * L 4 0 + ((m : ℂ) - 1) * (n : ℂ) * L 3 0) := by
    have h := hoff 4 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [d41, hn44, hm1] using h
  have e42 : d42 * L 4 2 =
      (n : ℂ) * L 3 2 + (3 * ((m : ℂ) - 2) * z * L 4 1 + ((m : ℂ) - 2) * (n : ℂ) * L 3 1) := by
    have h := hoff 4 (by norm_num) (by norm_num) 2 (by norm_num)
    simpa [d42, hn44, hm2] using h
  have e43 : d43 * L 4 3 =
      (n : ℂ) * L 3 3 + (2 * ((m : ℂ) - 3) * z * L 4 2 + ((m : ℂ) - 3) * (n : ℂ) * L 3 2) := by
    have h := hoff 4 (by norm_num) (by norm_num) 3 (by norm_num)
    simpa [d43, hn44, hm3] using h
  have e44 : (n : ℂ) * L 4 4 = z * L 4 3 + (n : ℂ) * L 3 3 := by
    have h := hdiag 4 (by norm_num) (by norm_num)
    simpa [hn44] using h
  -- Step-by-step compact elimination:
  have h11 : d10 * L 1 1 = (m : ℂ) * ((n : ℂ) - 3) := by
    apply mul_left_cancel₀ hn3_ne
    linear_combination d10 * e11 + z * e10
  have h20 : d10 * d20 * L 2 0 = ((n : ℂ) - 2) * ((n : ℂ) - 3) := by
    linear_combination d10 * e20 + ((n : ℂ) - 2) * e10
  have h21 : d10 * d20 * d21 * L 2 1 = ((n : ℂ) - 2) * ((n : ℂ) - 3) * q21 m n z := by
    have hs : d10 * d20 * d21 * L 2 1 =
        ((n : ℂ) - 2) * d20 * (d10 * L 1 1) +
        2 * ((m : ℂ) - 1) * z * (d10 * d20 * L 2 0) +
        ((m : ℂ) - 1) * ((n : ℂ) - 2) * d20 * (d10 * L 1 0) := by
      linear_combination d10 * d20 * e21
    rw [hs, h11, h20, e10]; simp only [d20, q21]; ring
  have h22 : d10 * d20 * d21 * L 2 2 =
      (m : ℂ) * ((m : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) *
        ((m : ℂ) * ((n : ℂ) - 2) - z) := by
    apply mul_left_cancel₀ hn2_ne
    have hs : ((n : ℂ) - 2) * (d10 * d20 * d21 * L 2 2) =
        z * (d10 * d20 * d21 * L 2 1) + ((n : ℂ) - 2) * d20 * d21 * (d10 * L 1 1) := by
      linear_combination d10 * d20 * d21 * e22
    rw [hs, h21, h11]; simp only [d20, d21, q21]; ring
  have h30 : d10 * d20 * d30 * L 3 0 = ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) := by
    have hs : d10 * d20 * d30 * L 3 0 = ((n : ℂ) - 1) * (d10 * d20 * L 2 0) := by
      linear_combination d10 * d20 * e30
    rw [hs, h20]; ring
  have h31 : d10 * d20 * d21 * d30 * d31 * L 3 1 =
      ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * q31 m n z := by
    have hs : d10 * d20 * d21 * d30 * d31 * L 3 1 =
        ((n : ℂ) - 1) * d30 * (d10 * d20 * d21 * L 2 1) +
        3 * ((m : ℂ) - 1) * z * d21 * (d10 * d20 * d30 * L 3 0) +
        ((m : ℂ) - 1) * ((n : ℂ) - 1) * d21 * d30 * (d10 * d20 * L 2 0) := by
      linear_combination d10 * d20 * d21 * d30 * e31
    rw [hs, h21, h30, h20]
    have hcore : d30 * q21 m n z + 3 * ((m : ℂ) - 1) * z * d21 + ((m : ℂ) - 1) * d21 * d30 = q31 m n z := by
      simp only [d21, d30, q21, q31]; ring
    linear_combination ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  have h32 : d10 * d20 * d21 * d30 * d31 * d32 * L 3 2 =
      ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * q32 m n z := by
    have hs : d10 * d20 * d21 * d30 * d31 * d32 * L 3 2 =
        ((n : ℂ) - 1) * d30 * d31 * (d10 * d20 * d21 * L 2 2) +
        2 * ((m : ℂ) - 2) * z * (d10 * d20 * d21 * d30 * d31 * L 3 1) +
        ((m : ℂ) - 2) * ((n : ℂ) - 1) * d30 * d31 * (d10 * d20 * d21 * L 2 1) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * e32
    rw [hs, h22, h31, h21]
    have hcore : d30 * d31 * ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) * ((n : ℂ) - 2) - z)) +
        2 * ((m : ℂ) - 2) * z * q31 m n z + ((m : ℂ) - 2) * d30 * d31 * q21 m n z = q32 m n z := by
      simp only [d30, d31, q21, q31, q32, q32_0, q32_1, q32_2, q32_3]; ring
    linear_combination ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  have h33 : d10 * d20 * d21 * d30 * d31 * d32 * L 3 3 =
      ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) *
        ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) *
          (((m : ℂ) * ((n : ℂ) - 1) - 2 * z) * (((m : ℂ) - 1) * ((n : ℂ) - 1) - z) *
            ((m : ℂ) * ((n : ℂ) - 2) - z) - z ^ 2)) := by
    apply mul_left_cancel₀ hn1_ne
    have hs : ((n : ℂ) - 1) * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 3) =
        z * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 2) +
        ((n : ℂ) - 1) * d30 * d31 * d32 * (d10 * d20 * d21 * L 2 2) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * d32 * e33
    rw [hs, h32, h22]
    have hcore : z * q32 m n z + d30 * d31 * d32 * ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) * ((n : ℂ) - 2) - z)) =
        ((n : ℂ) - 1) * ((m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) *
          (((m : ℂ) * ((n : ℂ) - 1) - 2 * z) * (((m : ℂ) - 1) * ((n : ℂ) - 1) - z) *
            ((m : ℂ) * ((n : ℂ) - 2) - z) - z ^ 2)) := by
      simp only [d30, d31, d32, q32, q32_0, q32_1, q32_2, q32_3]; ring
    linear_combination ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  have h40 : d10 * d20 * d30 * d40 * L 4 0 =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) := by
    have hs : d10 * d20 * d30 * d40 * L 4 0 = (n : ℂ) * (d10 * d20 * d30 * L 3 0) := by
      linear_combination d10 * d20 * d30 * e40
    rw [hs, h30]; ring
  have h41 : d10 * d20 * d21 * d30 * d31 * d40 * d41 * L 4 1 =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * q41 m n z := by
    have hs : d10 * d20 * d21 * d30 * d31 * d40 * d41 * L 4 1 =
        (n : ℂ) * d40 * (d10 * d20 * d21 * d30 * d31 * L 3 1) +
        4 * ((m : ℂ) - 1) * z * d21 * d31 * (d10 * d20 * d30 * d40 * L 4 0) +
        ((m : ℂ) - 1) * (n : ℂ) * d21 * d31 * d40 * (d10 * d20 * d30 * L 3 0) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * d40 * e41
    rw [hs, h31, h40, h30]
    have hcore : d40 * q31 m n z + 4 * ((m : ℂ) - 1) * z * d21 * d31 +
        ((m : ℂ) - 1) * d21 * d31 * d40 = q41 m n z := by
      simp only [d21, d31, d40, q31, q41]; ring
    linear_combination (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  have h42 : d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * L 4 2 =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * q42 m n z := by
    have hs : d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * L 4 2 =
        (n : ℂ) * d40 * d41 * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 2) +
        3 * ((m : ℂ) - 2) * z * d32 * (d10 * d20 * d21 * d30 * d31 * d40 * d41 * L 4 1) +
        ((m : ℂ) - 2) * (n : ℂ) * d32 * d40 * d41 * (d10 * d20 * d21 * d30 * d31 * L 3 1) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * e42
    rw [hs, h32, h41, h31]
    have hcore := q42_step (m : ℂ) (n : ℂ) z
    linear_combination (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  have h43 : d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * L 4 3 =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * q43 m n z := by
    have hs : d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * L 4 3 =
        (n : ℂ) * d40 * d41 * d42 * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 3) +
        2 * ((m : ℂ) - 3) * z * (d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * L 4 2) +
        ((m : ℂ) - 3) * (n : ℂ) * d40 * d41 * d42 * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 2) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * e43
    rw [hs, h33, h42, h32]
    have hcore := q43_step (m : ℂ) (n : ℂ) z
    linear_combination (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore
  apply mul_left_cancel₀ hn_ne
  have hs : (n : ℂ) * (d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * L 4 4) =
      z * (d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * L 4 3) +
      (n : ℂ) * d40 * d41 * d42 * d43 * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 3) := by
    linear_combination d10 * d20 * d21 * d30 * d31 * d32 * d40 * d41 * d42 * d43 * e44
  rw [hs, h43, h33]
  have hcore := q44_step (m : ℂ) (n : ℂ) z
  linear_combination (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * hcore

private lemma poly5_nonneg {a0 a1 a2 a3 a4 x : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (hx : 0 ≤ x) :
    0 ≤ a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 := by
  positivity

private lemma P4_main_ineq_pp {m n : ℝ} (hreg : (5 ≤ m ∧ 5 ≤ n) ∨ (m = 4 ∧ 6 ≤ n)) :
    let q3 : ℝ := 2 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n + 14 * m ^ 2 -
      14 * m * n ^ 2 + 10 * m * n + 14 * n ^ 2 - 32
    let r3 : ℝ := 4 * m ^ 3 * n ^ 3 - 25 * m ^ 3 * n ^ 2 + 31 * m ^ 3 * n -
      25 * m ^ 2 * n ^ 3 + 134 * m ^ 2 * n ^ 2 - 141 * m ^ 2 * n +
      31 * m * n ^ 3 - 141 * m * n ^ 2 + 152 * m * n
    let r2 : ℝ := 15 * m + 15 * n - 90
    66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
      4 * r2 * m * n * (m - 2) * (n - 2) + 4 * q3 * m * n + 16 * r3 <
      3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) * (3 * m * n - 4 * m - 4 * n + 4) := by
  intro q3 r3 r2
  rcases hreg with ⟨hm5, hn5⟩ | ⟨hm4, hn6⟩
  · let u := m - 5; let v := n - 5
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) *
        (3 * m * n - 4 * m - 4 * n + 4) -
        (66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
         4 * r2 * m * n * (m - 2) * (n - 2) + 4 * q3 * m * n + 16 * r3) =
        (833175 + 1175760 * v + 602550 * v ^ 2 + 132120 * v ^ 3 + 10395 * v ^ 4) +
        u * (1175760 + 1600002 * v + 791190 * v ^ 2 + 167814 * v ^ 3 + 12834 * v ^ 4) +
        u ^ 2 * (602550 + 791190 * v + 378126 * v ^ 2 + 77778 * v ^ 3 + 5796 * v ^ 4) +
        u ^ 3 * (132120 + 167814 * v + 77778 * v ^ 2 + 15570 * v ^ 3 + 1134 * v ^ 4) +
        u ^ 4 * (10395 + 12834 * v + 5796 * v ^ 2 + 1134 * v ^ 3 + 81 * v ^ 4) := by
      dsimp [u, v, r2, q3, r3]; ring
    have h0 : 0 ≤ 1175760 * v + 602550 * v ^ 2 + 132120 * v ^ 3 + 10395 * v ^ 4 := by positivity
    have h1 := poly5_nonneg (a0 := 1175760) (a1 := 1600002) (a2 := 791190) (a3 := 167814) (a4 := 12834) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h2 := poly5_nonneg (a0 := 602550) (a1 := 791190) (a2 := 378126) (a3 := 77778) (a4 := 5796) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h3 := poly5_nonneg (a0 := 132120) (a1 := 167814) (a2 := 77778) (a3 := 15570) (a4 := 1134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h4 := poly5_nonneg (a0 := 10395) (a1 := 12834) (a2 := 5796) (a3 := 1134) (a4 := 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
  · subst hm4; let v := n - 6; have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 - 8) * (3 * n - 8) *
        (3 * 4 * n - 4 * 4 - 4 * n + 4) -
        (66 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 * n - 4 * 4 - 4 * n + 4) +
         4 * r2 * 4 * n * (4 - 2) * (n - 2) + 4 * q3 * 4 * n + 16 * r3) =
        497664 + 539136 * v + 214272 * v ^ 2 + 36864 * v ^ 3 + 2304 * v ^ 4 := by
      dsimp [v, r2, q3, r3]; ring
    have hpos : 0 ≤ 539136 * v + 214272 * v ^ 2 + 36864 * v ^ 3 + 2304 * v ^ 4 := by positivity
    linarith

private lemma P4_main_ineq_pm {m n : ℝ} (hreg : (5 ≤ m ∧ 5 ≤ n) ∨ (m = 4 ∧ 6 ≤ n)) :
    let q3 : ℝ := 2 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n + 14 * m ^ 2 -
      14 * m * n ^ 2 + 10 * m * n + 14 * n ^ 2 - 32
    let r3 : ℝ := 4 * m ^ 3 * n ^ 3 - 25 * m ^ 3 * n ^ 2 + 31 * m ^ 3 * n -
      25 * m ^ 2 * n ^ 3 + 134 * m ^ 2 * n ^ 2 - 141 * m ^ 2 * n +
      31 * m * n ^ 3 - 141 * m * n ^ 2 + 152 * m * n
    let r2 : ℝ := 15 * m + 15 * n - 90
    66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
      4 * r2 * m * n * (m - 2) * (n - 2) + 4 * q3 * m * n + 16 * -r3 <
      3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) * (3 * m * n - 4 * m - 4 * n + 4) := by
  intro q3 r3 r2
  rcases hreg with ⟨hm5, hn5⟩ | ⟨hm4, hn6⟩
  · let u := m - 5; let v := n - 5
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) *
        (3 * m * n - 4 * m - 4 * n + 4) -
        (66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
         4 * r2 * m * n * (m - 2) * (n - 2) + 4 * q3 * m * n + 16 * -r3) =
        (746775 + 1129680 * v + 601590 * v ^ 2 + 133080 * v ^ 3 + 10395 * v ^ 4) +
        u * (1129680 + 1612226 * v + 808438 * v ^ 2 + 170406 * v ^ 3 + 12834 * v ^ 4) +
        u ^ 2 * (601590 + 808438 * v + 387214 * v ^ 2 + 78898 * v ^ 3 + 5796 * v ^ 4) +
        u ^ 3 * (133080 + 170406 * v + 78898 * v ^ 2 + 15698 * v ^ 3 + 1134 * v ^ 4) +
        u ^ 4 * (10395 + 12834 * v + 5796 * v ^ 2 + 1134 * v ^ 3 + 81 * v ^ 4) := by
      dsimp [u, v, r2, q3, r3]; ring
    have h0 : 0 ≤ 1129680 * v + 601590 * v ^ 2 + 133080 * v ^ 3 + 10395 * v ^ 4 := by positivity
    have h1 := poly5_nonneg (a0 := 1129680) (a1 := 1612226) (a2 := 808438) (a3 := 170406) (a4 := 12834) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h2 := poly5_nonneg (a0 := 601590) (a1 := 808438) (a2 := 387214) (a3 := 78898) (a4 := 5796) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h3 := poly5_nonneg (a0 := 133080) (a1 := 170406) (a2 := 78898) (a3 := 15698) (a4 := 1134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h4 := poly5_nonneg (a0 := 10395) (a1 := 12834) (a2 := 5796) (a3 := 1134) (a4 := 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
  · subst hm4; let v := n - 6; have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 - 8) * (3 * n - 8) *
        (3 * 4 * n - 4 * 4 - 4 * n + 4) -
        (66 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 * n - 4 * 4 - 4 * n + 4) +
         4 * r2 * 4 * n * (4 - 2) * (n - 2) + 4 * q3 * 4 * n + 16 * -r3) =
        400896 + 473088 * v + 202112 * v ^ 2 + 36224 * v ^ 3 + 2304 * v ^ 4 := by
      dsimp [v, r2, q3, r3]; ring
    have hpos : 0 ≤ 473088 * v + 202112 * v ^ 2 + 36224 * v ^ 3 + 2304 * v ^ 4 := by positivity
    linarith

private lemma P4_main_ineq_mp {m n : ℝ} (hreg : (5 ≤ m ∧ 5 ≤ n) ∨ (m = 4 ∧ 6 ≤ n)) :
    let q3 : ℝ := 2 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n + 14 * m ^ 2 -
      14 * m * n ^ 2 + 10 * m * n + 14 * n ^ 2 - 32
    let r3 : ℝ := 4 * m ^ 3 * n ^ 3 - 25 * m ^ 3 * n ^ 2 + 31 * m ^ 3 * n -
      25 * m ^ 2 * n ^ 3 + 134 * m ^ 2 * n ^ 2 - 141 * m ^ 2 * n +
      31 * m * n ^ 3 - 141 * m * n ^ 2 + 152 * m * n
    let r2 : ℝ := 15 * m + 15 * n - 90
    66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
      4 * r2 * m * n * (m - 2) * (n - 2) + 4 * -q3 * m * n + 16 * r3 <
      3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) * (3 * m * n - 4 * m - 4 * n + 4) := by
  intro q3 r3 r2
  rcases hreg with ⟨hm5, hn5⟩ | ⟨hm4, hn6⟩
  · let u := m - 5; let v := n - 5
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) *
        (3 * m * n - 4 * m - 4 * n + 4) -
        (66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
         4 * r2 * m * n * (m - 2) * (n - 2) + 4 * -q3 * m * n + 16 * r3) =
        (566775 + 1050480 * v + 586950 * v ^ 2 + 131880 * v ^ 3 + 10395 * v ^ 4) +
        u * (1050480 + 1546546 * v + 786470 * v ^ 2 + 168006 * v ^ 3 + 12834 * v ^ 4) +
        u ^ 2 * (586950 + 786470 * v + 378446 * v ^ 2 + 77906 * v ^ 3 + 5796 * v ^ 4) +
        u ^ 3 * (131880 + 168006 * v + 77906 * v ^ 2 + 15586 * v ^ 3 + 1134 * v ^ 4) +
        u ^ 4 * (10395 + 12834 * v + 5796 * v ^ 2 + 1134 * v ^ 3 + 81 * v ^ 4) := by
      dsimp [u, v, r2, q3, r3]; ring
    have h0 : 0 ≤ 1050480 * v + 586950 * v ^ 2 + 131880 * v ^ 3 + 10395 * v ^ 4 := by positivity
    have h1 := poly5_nonneg (a0 := 1050480) (a1 := 1546546) (a2 := 786470) (a3 := 168006) (a4 := 12834) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h2 := poly5_nonneg (a0 := 586950) (a1 := 786470) (a2 := 378446) (a3 := 77906) (a4 := 5796) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h3 := poly5_nonneg (a0 := 131880) (a1 := 168006) (a2 := 77906) (a3 := 15586) (a4 := 1134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h4 := poly5_nonneg (a0 := 10395) (a1 := 12834) (a2 := 5796) (a3 := 1134) (a4 := 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
  · subst hm4; let v := n - 6; have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 - 8) * (3 * n - 8) *
        (3 * 4 * n - 4 * 4 - 4 * n + 4) -
        (66 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 * n - 4 * 4 - 4 * n + 4) +
         4 * r2 * 4 * n * (4 - 2) * (n - 2) + 4 * -q3 * 4 * n + 16 * r3) =
        253440 + 440064 * v + 202624 * v ^ 2 + 36544 * v ^ 3 + 2304 * v ^ 4 := by
      dsimp [v, r2, q3, r3]; ring
    have hpos : 0 ≤ 440064 * v + 202624 * v ^ 2 + 36544 * v ^ 3 + 2304 * v ^ 4 := by positivity
    linarith

private lemma P4_main_ineq_mm {m n : ℝ} (hreg : (5 ≤ m ∧ 5 ≤ n) ∨ (m = 4 ∧ 6 ≤ n)) :
    let q3 : ℝ := 2 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n + 14 * m ^ 2 -
      14 * m * n ^ 2 + 10 * m * n + 14 * n ^ 2 - 32
    let r3 : ℝ := 4 * m ^ 3 * n ^ 3 - 25 * m ^ 3 * n ^ 2 + 31 * m ^ 3 * n -
      25 * m ^ 2 * n ^ 3 + 134 * m ^ 2 * n ^ 2 - 141 * m ^ 2 * n +
      31 * m * n ^ 3 - 141 * m * n ^ 2 + 152 * m * n
    let r2 : ℝ := 15 * m + 15 * n - 90
    66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
      4 * r2 * m * n * (m - 2) * (n - 2) + 4 * -q3 * m * n + 16 * -r3 <
      3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) * (3 * m * n - 4 * m - 4 * n + 4) := by
  intro q3 r3 r2
  rcases hreg with ⟨hm5, hn5⟩ | ⟨hm4, hn6⟩
  · let u := m - 5; let v := n - 5
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) *
        (3 * m * n - 4 * m - 4 * n + 4) -
        (66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
         4 * r2 * m * n * (m - 2) * (n - 2) + 4 * -q3 * m * n + 16 * -r3) =
        (480375 + 1004400 * v + 585990 * v ^ 2 + 132840 * v ^ 3 + 10395 * v ^ 4) +
        u * (1004400 + 1558770 * v + 803718 * v ^ 2 + 170598 * v ^ 3 + 12834 * v ^ 4) +
        u ^ 2 * (585990 + 803718 * v + 387534 * v ^ 2 + 79026 * v ^ 3 + 5796 * v ^ 4) +
        u ^ 3 * (132840 + 170598 * v + 79026 * v ^ 2 + 15714 * v ^ 3 + 1134 * v ^ 4) +
        u ^ 4 * (10395 + 12834 * v + 5796 * v ^ 2 + 1134 * v ^ 3 + 81 * v ^ 4) := by
      dsimp [u, v, r2, q3, r3]; ring
    have h0 : 0 ≤ 1004400 * v + 585990 * v ^ 2 + 132840 * v ^ 3 + 10395 * v ^ 4 := by positivity
    have h1 := poly5_nonneg (a0 := 1004400) (a1 := 1558770) (a2 := 803718) (a3 := 170598) (a4 := 12834) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h2 := poly5_nonneg (a0 := 585990) (a1 := 803718) (a2 := 387534) (a3 := 79026) (a4 := 5796) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h3 := poly5_nonneg (a0 := 132840) (a1 := 170598) (a2 := 79026) (a3 := 15714) (a4 := 1134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    have h4 := poly5_nonneg (a0 := 10395) (a1 := 12834) (a2 := 5796) (a3 := 1134) (a4 := 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv
    nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
  · subst hm4; let v := n - 6; have hv : 0 ≤ v := by dsimp [v]; linarith
    have hdiff : 3 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 - 8) * (3 * n - 8) *
        (3 * 4 * n - 4 * 4 - 4 * n + 4) -
        (66 * 4 * n * (4 - 2) * (n - 2) * (3 * 4 * n - 4 * 4 - 4 * n + 4) +
         4 * r2 * 4 * n * (4 - 2) * (n - 2) + 4 * -q3 * 4 * n + 16 * -r3) =
        156672 + 374016 * v + 190464 * v ^ 2 + 35904 * v ^ 3 + 2304 * v ^ 4 := by
      dsimp [v, r2, q3, r3]; ring
    have hpos : 0 ≤ 374016 * v + 190464 * v ^ 2 + 35904 * v ^ 3 + 2304 * v ^ 4 := by positivity
    linarith

private lemma P4_ne_zero_general {m n : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    (hreg : (5 ≤ m ∧ 5 ≤ n) ∨ (m = 4 ∧ 6 ≤ n)) {z : ℂ} (hz : ‖z‖ < m * n / 4) :
    P4 (m : ℂ) (n : ℂ) z ≠ 0 := by
  let R : ℝ := m * n / 4
  let f00 : ℂ := (m : ℂ) * (n : ℂ) - 3 * z
  let f10 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - 2 * z
  let f01 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - 2 * z
  let f20 : ℂ := ((m : ℂ) - 2) * (n : ℂ) - z
  let f11 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 1) - z
  let f02 : ℂ := (m : ℂ) * ((n : ℂ) - 2) - z
  let q3 : ℝ := 2 * m ^ 2 * n ^ 2 - 14 * m ^ 2 * n + 14 * m ^ 2 -
    14 * m * n ^ 2 + 10 * m * n + 14 * n ^ 2 - 32
  let r3 : ℝ := 4 * m ^ 3 * n ^ 3 - 25 * m ^ 3 * n ^ 2 + 31 * m ^ 3 * n -
    25 * m ^ 2 * n ^ 3 + 134 * m ^ 2 * n ^ 2 - 141 * m ^ 2 * n +
    31 * m * n ^ 3 - 141 * m * n ^ 2 + 152 * m * n
  let r2 : ℝ := 15 * m + 15 * n - 90
  have hid : 12 * P4 (m : ℂ) (n : ℂ) z =
      12 * (f00 * f10 * f01 * f20 * f11 * f02) -
      z ^ 2 * (66 * (f10 * f01 * f11) + (r2 : ℂ) * (f10 * f01) + (q3 : ℂ) * f00 + (r3 : ℂ)) := by
    simp only [P4, f00, f10, f01, f20, f11, f02, q3, r3, r2]
    push_cast; ring
  have hnorm_real : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hlb00 : m * n / 4 < ‖f00‖ := by
    have htri := norm_sub_norm_le ((m * n : ℝ) : ℂ) (3 * z)
    rw [hnorm_real _ (by positivity), norm_mul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num] at htri
    have hf : f00 = ((m * n : ℝ) : ℂ) - 3 * z := by simp only [f00]; push_cast; ring
    rw [hf]; linarith
  have hlb10 : (m - 2) * n / 2 < ‖f10‖ := by
    have htri := norm_sub_norm_le ((((m - 1) * n : ℝ)) : ℂ) (2 * z)
    rw [hnorm_real _ (by nlinarith), norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at htri
    have hf : f10 = (((m - 1) * n : ℝ) : ℂ) - 2 * z := by simp only [f10]; push_cast; ring
    rw [hf]; linarith
  have hlb01 : m * (n - 2) / 2 < ‖f01‖ := by
    have htri := norm_sub_norm_le (((m * (n - 1) : ℝ)) : ℂ) (2 * z)
    rw [hnorm_real _ (by nlinarith), norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at htri
    have hf : f01 = ((m * (n - 1) : ℝ) : ℂ) - 2 * z := by simp only [f01]; push_cast; ring
    rw [hf]; linarith
  have hlb20 : (3 * m - 8) * n / 4 < ‖f20‖ := by
    have htri := norm_sub_norm_le ((((m - 2) * n : ℝ)) : ℂ) z
    rw [hnorm_real _ (by nlinarith)] at htri
    have hf : f20 = (((m - 2) * n : ℝ) : ℂ) - z := by simp only [f20]; push_cast; ring
    rw [hf]; linarith
  have hlb02 : m * (3 * n - 8) / 4 < ‖f02‖ := by
    have htri := norm_sub_norm_le (((m * (n - 2) : ℝ)) : ℂ) z
    rw [hnorm_real _ (by nlinarith)] at htri
    have hf : f02 = ((m * (n - 2) : ℝ) : ℂ) - z := by simp only [f02]; push_cast; ring
    rw [hf]; linarith
  have hlb11 : (3 * m * n - 4 * m - 4 * n + 4) / 4 < ‖f11‖ := by
    have htri := norm_sub_norm_le ((((m - 1) * (n - 1) : ℝ)) : ℂ) z
    rw [hnorm_real _ (by nlinarith)] at htri
    have hf : f11 = (((m - 1) * (n - 1) : ℝ) : ℂ) - z := by simp only [f11]; push_cast; ring
    rw [hf]; linarith
  let L00 : ℝ := m * n / 4
  let L10 : ℝ := (m - 2) * n / 2
  let L01 : ℝ := m * (n - 2) / 2
  let L20 : ℝ := (3 * m - 8) * n / 4
  let L02 : ℝ := m * (3 * n - 8) / 4
  let L11 : ℝ := (3 * m * n - 4 * m - 4 * n + 4) / 4
  have hL00_pos : 0 < L00 := by dsimp [L00]; positivity
  have hL10_pos : 0 < L10 := by dsimp [L10]; nlinarith
  have hL01_pos : 0 < L01 := by dsimp [L01]; nlinarith
  have hL20_pos : 0 < L20 := by dsimp [L20]; nlinarith
  have hL02_pos : 0 < L02 := by dsimp [L02]; nlinarith
  have hL11_pos : 0 < L11 := by dsimp [L11]; nlinarith
  have hf00_ne : f00 ≠ 0 := norm_pos_iff.mp (lt_trans hL00_pos hlb00)
  have hf10_ne : f10 ≠ 0 := norm_pos_iff.mp (lt_trans hL10_pos hlb10)
  have hf01_ne : f01 ≠ 0 := norm_pos_iff.mp (lt_trans hL01_pos hlb01)
  have hf20_ne : f20 ≠ 0 := norm_pos_iff.mp (lt_trans hL20_pos hlb20)
  have hf11_ne : f11 ≠ 0 := norm_pos_iff.mp (lt_trans hL11_pos hlb11)
  have hf02_ne : f02 ≠ 0 := norm_pos_iff.mp (lt_trans hL02_pos hlb02)
  have hPJ_ne : f00 * f10 * f01 * f20 * f11 * f02 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf00_ne hf10_ne) hf01_ne) hf20_ne) hf11_ne) hf02_ne
  -- Show ‖12 * P4 / (12 * PJ4) - 1‖ < 1!
  have hratio : ‖z ^ 2 * (66 * (f10 * f01 * f11) + (r2 : ℂ) * (f10 * f01) + (q3 : ℂ) * f00 + (r3 : ℂ)) /
      (12 * (f00 * f10 * f01 * f20 * f11 * f02))‖ < 1 := by
    have hsplit : z ^ 2 * (66 * (f10 * f01 * f11) + (r2 : ℂ) * (f10 * f01) + (q3 : ℂ) * f00 + (r3 : ℂ)) /
        (12 * (f00 * f10 * f01 * f20 * f11 * f02)) =
        z ^ 2 * (66 / (12 * f00 * f20 * f02) +
                 (r2 : ℂ) / (12 * f00 * f20 * f11 * f02) +
                 (q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02) +
                 (r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)) := by
      field_simp [hf00_ne, hf10_ne, hf01_ne, hf20_ne, hf11_ne, hf02_ne]
    rw [hsplit, norm_mul, norm_pow]
    have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := by
      have : ‖z‖ ≤ R := hz.le
      nlinarith [norm_nonneg z]
    have hr2_nn : 0 ≤ r2 := by dsimp [r2]; linarith
    have hnorm_sum : ‖66 / (12 * f00 * f20 * f02) +
        (r2 : ℂ) / (12 * f00 * f20 * f11 * f02) +
        (q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02) +
        (r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖ ≤
        66 / (12 * L00 * L20 * L02) +
        r2 / (12 * L00 * L20 * L11 * L02) +
        |q3| / (12 * L10 * L01 * L20 * L11 * L02) +
        |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02) := by
      have ht1 : ‖66 / (12 * f00 * f20 * f02)‖ ≤ 66 / (12 * L00 * L20 * L02) := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(66 : ℂ)‖ = (66 : ℝ) by norm_num,
          show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
        gcongr
      have ht2 : ‖(r2 : ℂ) / (12 * f00 * f20 * f11 * f02)‖ ≤ r2 / (12 * L00 * L20 * L11 * L02) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr2_nn,
          norm_mul, norm_mul, norm_mul, norm_mul, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
        gcongr
      have ht3 : ‖(q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02)‖ ≤
          |q3| / (12 * L10 * L01 * L20 * L11 * L02) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
        gcongr
      have ht4 : ‖(r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖ ≤
          |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
        gcongr
      calc ‖66 / (12 * f00 * f20 * f02) + (r2 : ℂ) / (12 * f00 * f20 * f11 * f02) +
              (q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02) +
              (r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖
          ≤ ‖66 / (12 * f00 * f20 * f02) + (r2 : ℂ) / (12 * f00 * f20 * f11 * f02) +
              (q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02)‖ +
            ‖(r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖ := norm_add_le _ _
        _ ≤ ‖66 / (12 * f00 * f20 * f02) + (r2 : ℂ) / (12 * f00 * f20 * f11 * f02)‖ +
            ‖(q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02)‖ +
            ‖(r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖ := by linarith [norm_add_le (66 / (12 * f00 * f20 * f02) + (r2 : ℂ) / (12 * f00 * f20 * f11 * f02)) ((q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02))]
        _ ≤ ‖66 / (12 * f00 * f20 * f02)‖ + ‖(r2 : ℂ) / (12 * f00 * f20 * f11 * f02)‖ +
            ‖(q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02)‖ +
            ‖(r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖ := by linarith [norm_add_le (66 / (12 * f00 * f20 * f02)) ((r2 : ℂ) / (12 * f00 * f20 * f11 * f02))]
        _ ≤ _ := by linarith
    have hpoly_lt : R ^ 2 * (66 / (12 * L00 * L20 * L02) +
        r2 / (12 * L00 * L20 * L11 * L02) +
        |q3| / (12 * L10 * L01 * L20 * L11 * L02) +
        |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02)) < 1 := by
      have hden_pos : 0 < 12 * L00 * L10 * L01 * L20 * L11 * L02 := by positivity
      have hrew : R ^ 2 * (66 / (12 * L00 * L20 * L02) +
          r2 / (12 * L00 * L20 * L11 * L02) +
          |q3| / (12 * L10 * L01 * L20 * L11 * L02) +
          |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02)) =
          (R ^ 2 * (66 * L10 * L01 * L11 + r2 * L10 * L01 + |q3| * L00 + |r3|)) /
          (12 * L00 * L10 * L01 * L20 * L11 * L02) := by
        field_simp [hL00_pos.ne', hL10_pos.ne', hL01_pos.ne', hL20_pos.ne', hL11_pos.ne', hL02_pos.ne']
      rw [hrew, div_lt_one hden_pos]
      -- Clear the common factor (m*n)^2 / 256!
      have hmn_pos : 0 < m * n := by positivity
      suffices hmain : 66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
          4 * r2 * m * n * (m - 2) * (n - 2) + 4 * |q3| * m * n + 16 * |r3| <
          3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) * (3 * m * n - 4 * m - 4 * n + 4) by
        have heq1 : 12 * L00 * L10 * L01 * L20 * L11 * L02 =
            (m * n) ^ 2 / 256 * (3 * m * n * (m - 2) * (n - 2) * (3 * m - 8) * (3 * n - 8) *
              (3 * m * n - 4 * m - 4 * n + 4)) := by
          dsimp [L00, L10, L01, L20, L02, L11]; ring
        have heq2 : R ^ 2 * (66 * L10 * L01 * L11 + r2 * L10 * L01 + |q3| * L00 + |r3|) =
            (m * n) ^ 2 / 256 * (66 * m * n * (m - 2) * (n - 2) * (3 * m * n - 4 * m - 4 * n + 4) +
              4 * r2 * m * n * (m - 2) * (n - 2) + 4 * |q3| * m * n + 16 * |r3|) := by
          dsimp [R, L00, L10, L01, L11]; ring
        rw [heq1, heq2]
        exact mul_lt_mul_of_pos_left hmain (by positivity)
      rcases abs_cases q3 with ⟨hq3_eq, _⟩ | ⟨hq3_eq, _⟩ <;>
        rcases abs_cases r3 with ⟨hr3_eq, _⟩ | ⟨hr3_eq, _⟩ <;>
        rw [hq3_eq, hr3_eq]
      · exact P4_main_ineq_pp hreg
      · exact P4_main_ineq_pm hreg
      · exact P4_main_ineq_mp hreg
      · exact P4_main_ineq_mm hreg
    have hnn_sum : 0 ≤ 66 / (12 * L00 * L20 * L02) +
        r2 / (12 * L00 * L20 * L11 * L02) +
        |q3| / (12 * L10 * L01 * L20 * L11 * L02) +
        |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02) := by positivity
    calc ‖z‖ ^ 2 * ‖66 / (12 * f00 * f20 * f02) + (r2 : ℂ) / (12 * f00 * f20 * f11 * f02) +
            (q3 : ℂ) / (12 * f10 * f01 * f20 * f11 * f02) +
            (r3 : ℂ) / (12 * f00 * f10 * f01 * f20 * f11 * f02)‖
        ≤ R ^ 2 * (66 / (12 * L00 * L20 * L02) + r2 / (12 * L00 * L20 * L11 * L02) +
            |q3| / (12 * L10 * L01 * L20 * L11 * L02) +
            |r3| / (12 * L00 * L10 * L01 * L20 * L11 * L02)) :=
          mul_le_mul hzsq hnorm_sum (norm_nonneg _) (sq_nonneg R)
      _ < 1 := hpoly_lt
  intro hP0
  rw [hP0, mul_zero] at hid
  have heq : z ^ 2 * (66 * (f10 * f01 * f11) + (r2 : ℂ) * (f10 * f01) + (q3 : ℂ) * f00 + (r3 : ℂ)) =
      12 * (f00 * f10 * f01 * f20 * f11 * f02) := (sub_eq_zero.mp hid.symm).symm
  have h12PJ_ne : (12 : ℂ) * (f00 * f10 * f01 * f20 * f11 * f02) ≠ 0 :=
    mul_ne_zero (by norm_num) hPJ_ne
  rw [heq, div_self h12PJ_ne, norm_one] at hratio
  exact lt_irrefl 1 hratio

private lemma norm_sub_complex_gt {a b c R : ℝ} {z : ℂ} (hc : 0 ≤ c) (hsq : c ^ 2 ≤ a ^ 2 + b ^ 2)
    (hz : ‖z‖ < R) : c - R < ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hnorm_ge : c ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    rw [Complex.norm_def, Real.le_sqrt hc (Complex.normSq_nonneg _)]
    have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hns]; exact hsq
  have htri := norm_sub_norm_le ((a : ℂ) + (b : ℂ) * Complex.I) z
  rw [norm_sub_rev] at htri
  linarith

private lemma P4_4_4_ne_zero {z : ℂ} (hz : ‖z‖ < 4) : P4 4 4 z ≠ 0 := by
  let r1 : ℂ := (4301 / 1000 : ℝ)
  let r2 : ℂ := (10879 / 1000 : ℝ)
  let ρ1 : ℂ := ((5093 / 1000 : ℝ) : ℂ) + ((383 / 1000 : ℝ) : ℂ) * Complex.I
  let ρ1c : ℂ := ((5093 / 1000 : ℝ) : ℂ) + ((-(383 / 1000) : ℝ) : ℂ) * Complex.I
  let ρ2 : ℂ := ((7567 / 1000 : ℝ) : ℂ) + ((231 / 40 : ℝ) : ℂ) * Complex.I
  let ρ2c : ℂ := ((7567 / 1000 : ℝ) : ℂ) + ((-(231 / 40) : ℝ) : ℂ) * Complex.I
  let A : ℂ := 12 * (z - r1) * (z - r2) * (z - ρ1) * (z - ρ1c) * (z - ρ2) * (z - ρ2c)
  let E : ℂ := -(1499717239281990021 / 62500000000000000 : ℝ) +
    (137721394236927 / 15625000000000 : ℝ) * z +
    (11485855863 / 62500000000 : ℝ) * z ^ 2 -
    (8889579 / 31250000 : ℝ) * z ^ 3 +
    (867 / 50000 : ℝ) * z ^ 4
  have hPE : P4 4 4 z = A + E := by
    have hρ1 : (z - ρ1) * (z - ρ1c) = (z - (5093 / 1000 : ℂ)) ^ 2 + (383 / 1000 : ℂ) ^ 2 := by
      simp only [ρ1, ρ1c]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hρ2 : (z - ρ2) * (z - ρ2c) = (z - (7567 / 1000 : ℂ)) ^ 2 + (231 / 40 : ℂ) ^ 2 := by
      simp only [ρ2, ρ2c]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hA : A = 12 * (z - r1) * (z - r2) * ((z - ρ1) * (z - ρ1c)) * ((z - ρ2) * (z - ρ2c)) := by
      simp only [A]; ring
    rw [hA, hρ1, hρ2]
    simp only [P4, E, r1, r2]; push_cast; ring
  have h1 : (301 / 1000 : ℝ) < ‖z - r1‖ := by
    have htri := norm_sub_norm_le r1 z
    rw [norm_sub_rev, show ‖r1‖ = (4301 / 1000 : ℝ) by
      dsimp [r1]; rw [Complex.norm_real, Real.norm_eq_abs]; norm_num] at htri
    linarith
  have h2 : (6879 / 1000 : ℝ) < ‖z - r2‖ := by
    have htri := norm_sub_norm_le r2 z
    rw [norm_sub_rev, show ‖r2‖ = (10879 / 1000 : ℝ) by
      dsimp [r2]; rw [Complex.norm_real, Real.norm_eq_abs]; norm_num] at htri
    linarith
  have h3 : (1107 / 1000 : ℝ) < ‖z - ρ1‖ := by
    have := norm_sub_complex_gt (a := 5093 / 1000) (b := 383 / 1000) (c := 5107 / 1000) (R := 4)
      (by norm_num) (by norm_num) hz
    linarith
  have h4 : (1107 / 1000 : ℝ) < ‖z - ρ1c‖ := by
    have := norm_sub_complex_gt (a := 5093 / 1000) (b := -(383 / 1000)) (c := 5107 / 1000) (R := 4)
      (by norm_num) (by norm_num) hz
    linarith
  have h5 : (5518 / 1000 : ℝ) < ‖z - ρ2‖ := by
    have := norm_sub_complex_gt (a := 7567 / 1000) (b := 231 / 40) (c := 9518 / 1000) (R := 4)
      (by norm_num) (by norm_num) hz
    linarith
  have h6 : (5518 / 1000 : ℝ) < ‖z - ρ2c‖ := by
    have := norm_sub_complex_gt (a := 7567 / 1000) (b := -(231 / 40)) (c := 9518 / 1000) (R := 4)
      (by norm_num) (by norm_num) hz
    linarith
  have hA_gt : (900 : ℝ) < ‖A‖ := by
    have hprod : 12 * (301 / 1000 : ℝ) * (6879 / 1000) * (1107 / 1000) * (1107 / 1000) *
        (5518 / 1000) * (5518 / 1000) < ‖A‖ := by
      simp only [A, norm_mul, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
      gcongr
    linarith
  have hE_le : ‖E‖ ≤ 90 := by
    have hz4 : ‖z‖ ≤ 4 := hz.le
    have hz2 : ‖z‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg z]
    have hz3 : ‖z‖ ^ 3 ≤ 64 := by nlinarith [norm_nonneg z]
    have hz4p : ‖z‖ ^ 4 ≤ 256 := by nlinarith [norm_nonneg z]
    have htri : ‖E‖ ≤ 1499717239281990021 / 62500000000000000 +
        (137721394236927 / 15625000000000) * ‖z‖ +
        (11485855863 / 62500000000) * ‖z‖ ^ 2 +
        (8889579 / 31250000) * ‖z‖ ^ 3 +
        (867 / 50000) * ‖z‖ ^ 4 := by
      dsimp only [E]
      have ha1 := norm_add_le (-(1499717239281990021 / 62500000000000000 : ℂ) +
        (137721394236927 / 15625000000000 : ℂ) * z +
        (11485855863 / 62500000000 : ℂ) * z ^ 2 -
        (8889579 / 31250000 : ℂ) * z ^ 3) ((867 / 50000 : ℂ) * z ^ 4)
      have ha2 := norm_sub_le (-(1499717239281990021 / 62500000000000000 : ℂ) +
        (137721394236927 / 15625000000000 : ℂ) * z +
        (11485855863 / 62500000000 : ℂ) * z ^ 2) ((8889579 / 31250000 : ℂ) * z ^ 3)
      have ha3 := norm_add_le (-(1499717239281990021 / 62500000000000000 : ℂ) +
        (137721394236927 / 15625000000000 : ℂ) * z) ((11485855863 / 62500000000 : ℂ) * z ^ 2)
      have ha4 := norm_add_le (-(1499717239281990021 / 62500000000000000 : ℂ))
        ((137721394236927 / 15625000000000 : ℂ) * z)
      simp only [norm_neg, norm_mul, norm_pow, Complex.norm_div, Complex.norm_ofNat] at ha1 ha2 ha3 ha4
      push_cast
      linarith
    linarith
  intro h0
  rw [hPE] at h0
  have hAE : A = -E := eq_neg_of_add_eq_zero_left h0
  have hnm := congrArg norm hAE
  rw [norm_neg] at hnm
  linarith

private lemma P4_4_5_ne_zero {z : ℂ} (hz : ‖z‖ < 5) : P4 4 5 z ≠ 0 := by
  let r1 : ℂ := (559 / 100 : ℝ)
  let r2 : ℂ := (14179 / 1000 : ℝ)
  let ρ1 : ℂ := ((1717 / 250 : ℝ) : ℂ) + ((497 / 1000 : ℝ) : ℂ) * Complex.I
  let ρ1c : ℂ := ((1717 / 250 : ℝ) : ℂ) + ((-(497 / 1000) : ℝ) : ℂ) * Complex.I
  let ρ2 : ℂ := ((5207 / 500 : ℝ) : ℂ) + ((6693 / 1000 : ℝ) : ℂ) * Complex.I
  let ρ2c : ℂ := ((5207 / 500 : ℝ) : ℂ) + ((-(6693 / 1000) : ℝ) : ℂ) * Complex.I
  let A : ℂ := 12 * (z - r1) * (z - r2) * (z - ρ1) * (z - ρ1c) * (z - ρ2) * (z - ρ2c)
  let E : ℂ := (3372605348553913569 / 5000000000000000 : ℝ) -
    (16875040356508197 / 50000000000000 : ℝ) * z +
    (15768232372857 / 250000000000 : ℝ) * z ^ 2 -
    (692625473 / 125000000 : ℝ) * z ^ 3 +
    (14641 / 62500 : ℝ) * z ^ 4 -
    (1 / 250 : ℝ) * z ^ 5
  have hPE : P4 4 5 z = A + E := by
    have hρ1 : (z - ρ1) * (z - ρ1c) = (z - (1717 / 250 : ℂ)) ^ 2 + (497 / 1000 : ℂ) ^ 2 := by
      simp only [ρ1, ρ1c]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hρ2 : (z - ρ2) * (z - ρ2c) = (z - (5207 / 500 : ℂ)) ^ 2 + (6693 / 1000 : ℂ) ^ 2 := by
      simp only [ρ2, ρ2c]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hA : A = 12 * (z - r1) * (z - r2) * ((z - ρ1) * (z - ρ1c)) * ((z - ρ2) * (z - ρ2c)) := by
      simp only [A]; ring
    rw [hA, hρ1, hρ2]
    simp only [P4, E, r1, r2]; push_cast; ring
  have h1 : (59 / 100 : ℝ) < ‖z - r1‖ := by
    have htri := norm_sub_norm_le r1 z
    rw [norm_sub_rev, show ‖r1‖ = (559 / 100 : ℝ) by
      dsimp [r1]; rw [Complex.norm_real, Real.norm_eq_abs]; norm_num] at htri
    linarith
  have h2 : (9179 / 1000 : ℝ) < ‖z - r2‖ := by
    have htri := norm_sub_norm_le r2 z
    rw [norm_sub_rev, show ‖r2‖ = (14179 / 1000 : ℝ) by
      dsimp [r2]; rw [Complex.norm_real, Real.norm_eq_abs]; norm_num] at htri
    linarith
  have h3 : (1885 / 1000 : ℝ) < ‖z - ρ1‖ := by
    have := norm_sub_complex_gt (a := 1717 / 250) (b := 497 / 1000) (c := 6885 / 1000) (R := 5)
      (by norm_num) (by norm_num) hz
    linarith
  have h4 : (1885 / 1000 : ℝ) < ‖z - ρ1c‖ := by
    have := norm_sub_complex_gt (a := 1717 / 250) (b := -(497 / 1000)) (c := 6885 / 1000) (R := 5)
      (by norm_num) (by norm_num) hz
    linarith
  have h5 : (7379 / 1000 : ℝ) < ‖z - ρ2‖ := by
    have := norm_sub_complex_gt (a := 5207 / 500) (b := 6693 / 1000) (c := 12379 / 1000) (R := 5)
      (by norm_num) (by norm_num) hz
    linarith
  have h6 : (7379 / 1000 : ℝ) < ‖z - ρ2c‖ := by
    have := norm_sub_complex_gt (a := 5207 / 500) (b := -(6693 / 1000)) (c := 12379 / 1000) (R := 5)
      (by norm_num) (by norm_num) hz
    linarith
  have hA_gt : (12000 : ℝ) < ‖A‖ := by
    have hprod : 12 * (59 / 100 : ℝ) * (9179 / 1000) * (1885 / 1000) * (1885 / 1000) *
        (7379 / 1000) * (7379 / 1000) < ‖A‖ := by
      simp only [A, norm_mul, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
      gcongr
    linarith
  have hE_le : ‖E‖ ≤ 5000 := by
    have hz5 : ‖z‖ ≤ 5 := hz.le
    have hz2 : ‖z‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg z]
    have hz3 : ‖z‖ ^ 3 ≤ 125 := by nlinarith [norm_nonneg z]
    have hz4 : ‖z‖ ^ 4 ≤ 625 := by nlinarith [norm_nonneg z]
    have hz5p : ‖z‖ ^ 5 ≤ 3125 := by nlinarith [norm_nonneg z]
    have htri : ‖E‖ ≤ 3372605348553913569 / 5000000000000000 +
        (16875040356508197 / 50000000000000) * ‖z‖ +
        (15768232372857 / 250000000000) * ‖z‖ ^ 2 +
        (692625473 / 125000000) * ‖z‖ ^ 3 +
        (14641 / 62500) * ‖z‖ ^ 4 +
        (1 / 250) * ‖z‖ ^ 5 := by
      dsimp only [E]
      have ha1 := norm_sub_le ((3372605348553913569 / 5000000000000000 : ℂ) -
        (16875040356508197 / 50000000000000 : ℂ) * z +
        (15768232372857 / 250000000000 : ℂ) * z ^ 2 -
        (692625473 / 125000000 : ℂ) * z ^ 3 +
        (14641 / 62500 : ℂ) * z ^ 4) ((1 / 250 : ℂ) * z ^ 5)
      have ha2 := norm_add_le ((3372605348553913569 / 5000000000000000 : ℂ) -
        (16875040356508197 / 50000000000000 : ℂ) * z +
        (15768232372857 / 250000000000 : ℂ) * z ^ 2 -
        (692625473 / 125000000 : ℂ) * z ^ 3) ((14641 / 62500 : ℂ) * z ^ 4)
      have ha3 := norm_sub_le ((3372605348553913569 / 5000000000000000 : ℂ) -
        (16875040356508197 / 50000000000000 : ℂ) * z +
        (15768232372857 / 250000000000 : ℂ) * z ^ 2) ((692625473 / 125000000 : ℂ) * z ^ 3)
      have ha4 := norm_add_le ((3372605348553913569 / 5000000000000000 : ℂ) -
        (16875040356508197 / 50000000000000 : ℂ) * z) ((15768232372857 / 250000000000 : ℂ) * z ^ 2)
      have ha5 := norm_sub_le (3372605348553913569 / 5000000000000000 : ℂ)
        ((16875040356508197 / 50000000000000 : ℂ) * z)
      simp only [norm_mul, norm_pow, Complex.norm_div, Complex.norm_ofNat, norm_one] at ha1 ha2 ha3 ha4 ha5
      push_cast
      linarith
    linarith
  intro h0
  rw [hPE] at h0
  have hAE : A = -E := eq_neg_of_add_eq_zero_left h0
  have hnm := congrArg norm hAE
  rw [norm_neg] at hnm
  linarith

private lemma P4_ne_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ < ((m : ℝ) * n) / 4) : P4 (m : ℂ) (n : ℂ) z ≠ 0 := by
  by_cases h5 : 5 ≤ m ∧ 5 ≤ n
  · exact P4_ne_zero_general (by exact_mod_cast hm) (by exact_mod_cast hn)
      (Or.inl ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩) hz
  · by_cases hm4 : m = 4
    · subst hm4
      by_cases hn4 : n = 4
      · subst hn4
        have hz' : ‖z‖ < 4 := by norm_num at hz; exact hz
        simpa using P4_4_4_ne_zero hz'
      · by_cases hn5 : n = 5
        · subst hn5
          have hz' : ‖z‖ < 5 := by norm_num at hz; exact hz
          simpa using P4_4_5_ne_zero hz'
        · exact P4_ne_zero_general (by norm_num) (by exact_mod_cast hn)
            (Or.inr ⟨by norm_num, by exact_mod_cast (show 6 ≤ n by omega)⟩) hz
    · have hn4 : n = 4 := by omega
      subst hn4
      rw [P4_symm]
      have hz' : ‖z‖ < ((4 : ℝ) * m) / 4 := by linarith
      by_cases hm5 : m = 5
      · subst hm5
        have hz5 : ‖z‖ < 5 := by norm_num at hz'; exact hz'
        simpa using P4_4_5_ne_zero hz5
      · exact P4_ne_zero_general (by norm_num) (by exact_mod_cast hm)
          (Or.inr ⟨by norm_num, by exact_mod_cast (show 6 ≤ m by omega)⟩) hz'

end
end OMA.P_arxiv_2602_07563_R1_H2

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1.H2 := by
  intro m n hm hn z hz L h00 hoff hdiag hL0
  have hid := OMA.P_arxiv_2602_07563_R1_H2.P4_elim hm hn z L h00 hoff hdiag
  dsimp only at hid
  rw [hL0, mul_zero] at hid
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℂ) - 1 ≠ 0 := by
    have : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hm2_ne : (m : ℂ) - 2 ≠ 0 := by
    have : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hm3_ne : (m : ℂ) - 3 ≠ 0 := by
    have : ((m - 3 : ℕ) : ℂ) = (m : ℂ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ m)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := by
    have : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n : ℂ) - 2 ≠ 0 := by
    have : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn3_ne : (n : ℂ) - 3 ≠ 0 := by
    have : ((n - 3 : ℕ) : ℂ) = (n : ℂ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; simp
    rw [← this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hP4_ne := OMA.P_arxiv_2602_07563_R1_H2.P4_ne_zero hm hn hz
  have hrhs_ne :
      (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((m : ℂ) - 3) *
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) *
      OMA.P_arxiv_2602_07563_R1_H2.P4 (m : ℂ) (n : ℂ) z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hm2_ne) hm3_ne) hn_ne) hn1_ne) hn2_ne) hn3_ne) hP4_ne
  exact hrhs_ne hid.symm
