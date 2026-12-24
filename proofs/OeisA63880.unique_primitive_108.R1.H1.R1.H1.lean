import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `OeisA63880.unique_primitive_108.R1.H1.R1.H1`

No solution exists to `σ 1 (2^a) * σ 1 (q^b) * σ 1 (r^c) = 2 * ((2^a + 1) * (q^b + 1) * (r^c + 1))`
for primes `5 ≤ q < r`, `a ≥ 2`, and odd `b, c ≥ 3`.

Write `s = σ 1 (2^a) = 2^(a+1) - 1`, `b = 2k + 1`, `c = 2l + 1`, `q^b + 1 = (q + 1) M`,
`r^c + 1 = (r + 1) N`, `q M - 1 = (q - 1) E₁`, and `r N - 1 = (r - 1) E₂`.
* Modulo `4`: `s E₁ E₂ = 2 (2^a + 1) M N` has `2 ‖ RHS`, while `E₁ ≡ k + 1` and `E₂ ≡ l + 1`
  modulo `4`, ruling out `k = l = 1` so `b ≥ 5 ∨ c ≥ 5`.
* Clearing denominators yields `D M N = s q M + s r N - s` with
  `D = s (q + r - 1) - 3 (q - 1) (r - 1) ≥ 1` odd. Comparing terms forces `s ≤ 3 q - 5` (since
  `s` is odd and `3 ∤ s + 1 = 2^(a+1)`), hence `2 r ≤ (3 q - 2)(q - 1) - 1` and
  `2 s r < q^4 - q^3 + q^2 - q + 1`.
* If `b ≥ 5` and `c ≥ 5`, both `2 s r < M` and `2 s q < N`, contradicting `D M N < s q M + s r N`.
* If `b = 3` and `c ≥ 5`, `X = D M - s r` satisfies `X N = s (q - 1)(q^2 + 1)`, so `4 ∣ X` (`X ≥ 4`),
  contradicting `4 (r^4 - r^3 + r^2 - r + 1) > (3 q - 5)(q - 1)(q^2 + 1)`.
* If `b ≥ 5` and `c = 3`, `2 s r < M` yields `(2 D - 1) N < 2 s q`, which rules out `D ≥ 3`. For
  `D = 1`, `Y = N - s q` satisfies `Y M = s (r - 1)(r^2 + 1)` and `4 ∣ Y`, ruling out `5 q ≤ 2 r`
  (where `2 Y ≥ r^2` contradicts `2 M Y < M r^2`), `16 r ≤ 21 q` (via `4 ≤ Y`), and
  `21 q < 16 r < 40 q` (directly from `M ≥ q^4 - q^3 + q^2 - q + 1`).
-/

open OeisA63880
open scoped ArithmeticFunction.sigma

private lemma oddpow8 {r v m : ℤ} (hv : r = 2 * v + 1) (hm : v * (v + 1) = 2 * m) (l : ℕ) :
    ∃ N n w : ℤ, r ^ (2 * l + 1) + 1 = (r + 1) * N ∧ N = 2 * n + 1 ∧
      r * N - 1 = (r - 1) * (8 * w + l + 1) := by
  have hr2 : r ^ 2 = 8 * m + 1 := by
    rw [hv]
    linear_combination 4 * hm
  induction l with
  | zero => exact ⟨1, 0, 0, by ring, by ring, by simp⟩
  | succ l ih =>
    obtain ⟨N, n, w, h1, h2, h3⟩ := ih
    refine ⟨r ^ 2 * N - (r - 1), (8 * m + 1) * n + 4 * m - v, m * (8 * w + l + 1) + w, ?_, ?_, ?_⟩
    · linear_combination r ^ 2 * h1
    · linear_combination r ^ 2 * h2 + (2 * n + 1) * hr2 - hv
    · push_cast
      linear_combination r ^ 2 * h3 + (r - 1) * (8 * w + l + 1) * hr2

private lemma nlow {q N P : ℤ} {n m : ℕ} (hq : 1 ≤ q) (h : q ^ n + 1 = (q + 1) * N) (hm : m ≤ n)
    (hP : (q + 1) * P = q ^ m + 1) : P ≤ N := by
  have hpow : q ^ m ≤ q ^ n := pow_le_pow_right₀ hq hm
  exact le_of_mul_le_mul_left (by linarith : (q + 1) * P ≤ (q + 1) * N) (by linarith)

private lemma four_le_of_mul_odd {X N n t : ℤ} (hX : 0 < X) (hN : N = 2 * n + 1)
    (h4 : X * N = 4 * t) : 4 ≤ X := by
  let xr : ℤ := X % 4
  let nr : ℤ := n % 2
  have hXeq : X = 4 * (X / 4) + xr := by dsimp only [xr]; omega
  have hneq : n = 2 * (n / 2) + nr := by dsimp only [nr]; omega
  have hxr0 : 0 ≤ xr := Int.emod_nonneg X (by norm_num)
  have hxr4 : xr < 4 := Int.emod_lt_of_pos X (by norm_num)
  have hnr0 : 0 ≤ nr := Int.emod_nonneg n (by norm_num)
  have hnr2 : nr < 2 := Int.emod_lt_of_pos n (by norm_num)
  have hrem : ∃ z : ℤ, xr * (2 * nr + 1) = 4 * z := by
    refine ⟨t - (X / 4) * N - xr * (n / 2), ?_⟩
    linear_combination h4 - N * hXeq - xr * hN - 2 * xr * hneq
  obtain ⟨z, hz⟩ := hrem
  have hxr_zero : xr = 0 := by
    have hxc : xr = 0 ∨ xr = 1 ∨ xr = 2 ∨ xr = 3 := by omega
    have hnc : nr = 0 ∨ nr = 1 := by omega
    rcases hxc with h1 | h1 | h1 | h1 <;> rcases hnc with h2 | h2 <;>
      rw [h1, h2] at hz <;> omega
  omega

private lemma poly_2sr {q : ℤ} (hq : 5 ≤ q) :
    (3 * q - 5) * ((3 * q - 2) * (q - 1) - 1) < q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
  let x : ℤ := q - 5
  have hx : 0 ≤ x := by dsimp only [x]; omega
  have hpos : 0 < 11 + 31 * x + 31 * x ^ 2 + 10 * x ^ 3 + x ^ 4 := by positivity
  have heq : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 - (3 * q - 5) * ((3 * q - 2) * (q - 1) - 1) =
      11 + 31 * x + 31 * x ^ 2 + 10 * x ^ 3 + x ^ 4 := by
    dsimp only [x]
    ring
  linarith

private lemma poly_2sq {q r : ℤ} (hq : 5 ≤ q) (hqr : q + 2 ≤ r) :
    2 * (3 * q - 5) * q < r ^ 4 - r ^ 3 + r ^ 2 - r + 1 := by
  let x : ℤ := q - 5
  let y : ℤ := r - q - 2
  have hx : 0 ≤ x := by dsimp only [x]; omega
  have hy : 0 ≤ y := by dsimp only [y]; omega
  have hpos : 0 < 2001 + 1238 * y + 274 * y ^ 2 + 27 * y ^ 3 + y ^ 4 + 1188 * x +
      548 * x * y + 81 * x * y ^ 2 + 4 * x * y ^ 3 + 268 * x ^ 2 + 81 * x ^ 2 * y +
      6 * x ^ 2 * y ^ 2 + 27 * x ^ 3 + 4 * x ^ 3 * y + x ^ 4 := by positivity
  have heq : r ^ 4 - r ^ 3 + r ^ 2 - r + 1 - 2 * (3 * q - 5) * q =
      2001 + 1238 * y + 274 * y ^ 2 + 27 * y ^ 3 + y ^ 4 + 1188 * x +
      548 * x * y + 81 * x * y ^ 2 + 4 * x * y ^ 3 + 268 * x ^ 2 + 81 * x ^ 2 * y +
      6 * x ^ 2 * y ^ 2 + 27 * x ^ 3 + 4 * x ^ 3 * y + x ^ 4 := by
    dsimp only [x, y]
    ring
  linarith

private lemma poly_case2 {q r : ℤ} (hq : 5 ≤ q) (hqr : q + 2 ≤ r) :
    (3 * q - 5) * (q - 1) * (q ^ 2 + 1) < 4 * (r ^ 4 - r ^ 3 + r ^ 2 - r + 1) := by
  let x : ℤ := q - 5
  let y : ℤ := r - q - 2
  have hx : 0 ≤ x := by dsimp only [x]; omega
  have hy : 0 ≤ y := by dsimp only [y]; omega
  have hpos : 0 < 7364 + 4952 * y + 1096 * y ^ 2 + 108 * y ^ 3 + 4 * y ^ 4 + 3980 * x +
      2192 * x * y + 324 * x * y ^ 2 + 16 * x * y ^ 3 + 758 * x ^ 2 + 324 * x ^ 2 * y +
      24 * x ^ 2 * y ^ 2 + 56 * x ^ 3 + 16 * x ^ 3 * y + x ^ 4 := by positivity
  have heq : 4 * (r ^ 4 - r ^ 3 + r ^ 2 - r + 1) - (3 * q - 5) * (q - 1) * (q ^ 2 + 1) =
      7364 + 4952 * y + 1096 * y ^ 2 + 108 * y ^ 3 + 4 * y ^ 4 + 3980 * x +
      2192 * x * y + 324 * x * y ^ 2 + 16 * x * y ^ 3 + 758 * x ^ 2 + 324 * x ^ 2 * y +
      24 * x ^ 2 * y ^ 2 + 56 * x ^ 3 + 16 * x ^ 3 * y + x ^ 4 := by
    dsimp only [x, y]
    ring
  linarith

private lemma poly_D3 {q r : ℤ} (hq : 5 ≤ q) (hqr : q + 2 ≤ r) :
    6 * q + 6 * q * (q - 1) * (r - 1) < 5 * (q + r - 1) * (r ^ 2 - r + 1) := by
  let x : ℤ := q - 5
  let y : ℤ := r - q - 2
  have hx : 0 ≤ x := by dsimp only [x]; omega
  have hy : 0 ≤ y := by dsimp only [y]; omega
  have hpos : 0 < 1615 + 810 * y + 120 * y ^ 2 + 5 * y ^ 3 + 695 * x + 251 * x * y +
      20 * x * y ^ 2 + 95 * x ^ 2 + 19 * x ^ 2 * y + 4 * x ^ 3 := by positivity
  have heq : 5 * (q + r - 1) * (r ^ 2 - r + 1) - (6 * q + 6 * q * (q - 1) * (r - 1)) =
      1615 + 810 * y + 120 * y ^ 2 + 5 * y ^ 3 + 695 * x + 251 * x * y +
      20 * x * y ^ 2 + 95 * x ^ 2 + 19 * x ^ 2 * y + 4 * x ^ 3 := by
    dsimp only [x, y]
    ring
  linarith

private lemma poly_3A {q r : ℤ} (hqr : q + 2 ≤ r) (hrq : 16 * r ≤ 21 * q) :
    (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) <
      4 * (q + r - 1) * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) := by
  let u : ℤ := 21 * q - 16 * r
  let v : ℤ := r - q - 2
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hpos : 0 < 50285990 + 110801545 * v + 93917065 * v ^ 2 + 37413205 * v ^ 3 +
      6663135 * v ^ 4 + 364240 * v ^ 5 + 12091510 * u + 23112060 * u * v +
      16401625 * u * v ^ 2 + 5109210 * u * v ^ 3 + 587565 * u * v ^ 4 + 1003195 * u ^ 2 +
      1488935 * u ^ 2 * v + 734220 * u ^ 2 * v ^ 2 + 120260 * u ^ 2 * v ^ 3 + 38515 * u ^ 3 +
      38850 * u ^ 3 * v + 9790 * u ^ 3 * v ^ 2 + 705 * u ^ 4 + 360 * u ^ 4 * v + 5 * u ^ 5 := by
    positivity
  have heq : 3125 * (4 * (q + r - 1) * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) -
      (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1)) =
      50285990 + 110801545 * v + 93917065 * v ^ 2 + 37413205 * v ^ 3 +
      6663135 * v ^ 4 + 364240 * v ^ 5 + 12091510 * u + 23112060 * u * v +
      16401625 * u * v ^ 2 + 5109210 * u * v ^ 3 + 587565 * u * v ^ 4 + 1003195 * u ^ 2 +
      1488935 * u ^ 2 * v + 734220 * u ^ 2 * v ^ 2 + 120260 * u ^ 2 * v ^ 3 + 38515 * u ^ 3 +
      38850 * u ^ 3 * v + 9790 * u ^ 3 * v ^ 2 + 705 * u ^ 4 + 360 * u ^ 4 * v + 5 * u ^ 5 := by
    dsimp only [u, v]
    ring
  linarith

private lemma poly_3B1 {q r : ℤ} (hq : 9 ≤ q) (hrq : 21 * q + 1 ≤ 16 * r) :
    15 * q ^ 2 * r ^ 3 < 2 * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) *
      ((q + r - 1) * (r ^ 2 - r + 1) - q * (3 * (q - 1) * (r - 1) + 1)) := by
  let u : ℤ := 16 * r - 21 * q - 1
  let v : ℤ := q - 9
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hpos : 0 < 2721892200 + 3095235780 * v + 1237249470 * v ^ 2 + 244925775 * v ^ 3 +
      26505360 * v ^ 4 + 1555881 * v ^ 5 + 43746 * v ^ 6 + 378 * v ^ 7 + 975862820 * u +
      699040980 * u * v + 206261925 * u * v ^ 2 + 32148030 * u * v ^ 3 + 2795379 * u * v ^ 4 +
      128714 * u * v ^ 5 + 2454 * u * v ^ 6 + 7361870 * u ^ 2 + 4371705 * u ^ 2 * v +
      1026900 * u ^ 2 * v ^ 2 + 119475 * u ^ 2 * v ^ 3 + 6894 * u ^ 2 * v ^ 4 +
      158 * u ^ 2 * v ^ 5 + 10595 * u ^ 3 + 5110 * u ^ 3 * v + 905 * u ^ 3 * v ^ 2 +
      70 * u ^ 3 * v ^ 3 + 2 * u ^ 3 * v ^ 4 := by positivity
  have heq : 4096 * (2 * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) *
      ((q + r - 1) * (r ^ 2 - r + 1) - q * (3 * (q - 1) * (r - 1) + 1)) - 15 * q ^ 2 * r ^ 3) =
      2721892200 + 3095235780 * v + 1237249470 * v ^ 2 + 244925775 * v ^ 3 +
      26505360 * v ^ 4 + 1555881 * v ^ 5 + 43746 * v ^ 6 + 378 * v ^ 7 + 975862820 * u +
      699040980 * u * v + 206261925 * u * v ^ 2 + 32148030 * u * v ^ 3 + 2795379 * u * v ^ 4 +
      128714 * u * v ^ 5 + 2454 * u * v ^ 6 + 7361870 * u ^ 2 + 4371705 * u ^ 2 * v +
      1026900 * u ^ 2 * v ^ 2 + 119475 * u ^ 2 * v ^ 3 + 6894 * u ^ 2 * v ^ 4 +
      158 * u ^ 2 * v ^ 5 + 10595 * u ^ 3 + 5110 * u ^ 3 * v + 905 * u ^ 3 * v ^ 2 +
      70 * u ^ 3 * v ^ 3 + 2 * u ^ 3 * v ^ 4 := by
    dsimp only [u, v]
    ring
  linarith

private lemma core_case3_D1_c {q r s M N Y u : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hqu : q = 2 * u + 1) (hM5 : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ M)
    (hN3 : N = r ^ 2 - r + 1) (hsD : s * (q + r - 1) = 3 * (q - 1) * (r - 1) + 1)
    (hY_def : Y = N - s * q) (hYM : Y * M = s * (r - 1) * (r ^ 2 + 1)) (hY_pos : 0 < Y)
    (h52 : ¬ 5 * q ≤ 2 * r) (h1621 : ¬ 16 * r ≤ 21 * q) : False := by
  have hqrm_pos : 0 < q + r - 1 := by omega
  have hYnum : (q + r - 1) * Y =
      (q + r - 1) * (r ^ 2 - r + 1) - q * (3 * (q - 1) * (r - 1) + 1) := by
    rw [hY_def, hN3]
    linear_combination -q * hsD
  have hle_main : (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) *
      ((q + r - 1) * (r ^ 2 - r + 1) - q * (3 * (q - 1) * (r - 1) + 1)) ≤
      (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) := by
    have h1 : (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * Y ≤ s * (r - 1) * (r ^ 2 + 1) := by
      rw [← hYM]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hqrm_pos)
    have hlhs : (q + r - 1) * ((q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * Y) =
        (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) *
          ((q + r - 1) * (r ^ 2 - r + 1) - q * (3 * (q - 1) * (r - 1) + 1)) := by
      linear_combination (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * hYnum
    have hrhs : (q + r - 1) * (s * (r - 1) * (r ^ 2 + 1)) =
        (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) := by
      linear_combination (r - 1) * (r ^ 2 + 1) * hsD
    linarith
  by_cases hq9 : 9 ≤ q
  · have hrhs_le : 2 * ((3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1)) ≤
        15 * q ^ 2 * r ^ 3 := by
      have h1 : 3 * (q - 1) * (r - 1) + 1 ≤ 3 * q * r := by nlinarith
      have h2 : (r - 1) * (r ^ 2 + 1) ≤ r ^ 3 := by nlinarith
      have h3 : (3 * (q - 1) * (r - 1) + 1) * ((r - 1) * (r ^ 2 + 1)) ≤
          3 * q * r * r ^ 3 := by
        have hb : 0 ≤ (r - 1) * (r ^ 2 + 1) := by nlinarith
        exact mul_le_mul h1 h2 hb (by nlinarith)
      have hassoc : (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) =
          (3 * (q - 1) * (r - 1) + 1) * ((r - 1) * (r ^ 2 + 1)) := by ring
      have h4 : 2 * (3 * q * r * r ^ 3) ≤ 15 * q ^ 2 * r ^ 3 := by
        have h2r5q : 2 * r ≤ 5 * q := by omega
        have hrpos : 0 ≤ 3 * q * r ^ 3 := by
          have : 0 ≤ q := by omega
          have : 0 ≤ r := by omega
          positivity
        have hmul := mul_le_mul_of_nonneg_right h2r5q hrpos
        linarith [show 2 * (3 * q * r * r ^ 3) = (2 * r) * (3 * q * r ^ 3) by ring,
          show 15 * q ^ 2 * r ^ 3 = (5 * q) * (3 * q * r ^ 3) by ring]
      linarith
    have hlt := poly_3B1 hq9 (Int.add_one_le_iff.mpr (not_le.mp h1621))
    linarith
  · have hq57 : q = 5 ∨ q = 7 := by omega
    rcases hq57 with rfl | rfl
    · have hrc : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hle_main
    · have hrc : r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨
          r = 17 := by omega
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hle_main

private lemma core_case3_D1 {q r s M N u v m : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hqu : q = 2 * u + 1) (hrv : r = 2 * v + 1)
    (hs7 : 7 ≤ s) (hs_le : s ≤ 3 * q - 5) (hModd : M = 2 * m + 1)
    (hM21 : 21 ≤ M) (hM5 : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ M)
    (hN3 : N = r ^ 2 - r + 1) (h2srM : 2 * s * r < M)
    (hD1 : s * (q + r - 1) - 3 * (q - 1) * (r - 1) = 1)
    (hmain : (s * (q + r - 1) - 3 * (q - 1) * (r - 1)) * M * N = s * q * M + s * r * N - s) :
    False := by
  have hsD : s * (q + r - 1) = 3 * (q - 1) * (r - 1) + 1 := by linarith
  let Y : ℤ := N - s * q
  have hYM : Y * M = s * (r - 1) * (r ^ 2 + 1) := by
    dsimp only [Y]
    linear_combination hmain - M * N * hD1 + s * r * hN3
  have hY_pos : 0 < Y := by
    have hpos : 0 < s * (r - 1) * (r ^ 2 + 1) := by
      have : 0 < s := by omega
      have : 0 < r - 1 := by omega
      positivity
    nlinarith
  have hY4_mul : Y * M = 4 * (s * v * (2 * v ^ 2 + 2 * v + 1)) := by
    rw [hYM, hrv]
    ring
  have hY4 : 4 ≤ Y := four_le_of_mul_odd hY_pos hModd hY4_mul
  by_cases h52 : 5 * q ≤ 2 * r
  · have hr3 : (r - 1) * (r ^ 2 + 1) ≤ r ^ 3 := by nlinarith
    have h2MY : 2 * M * Y < M * r ^ 2 := by
      have h1 : 2 * M * Y = 2 * s * ((r - 1) * (r ^ 2 + 1)) := by linear_combination 2 * hYM
      have h2 : 2 * s * ((r - 1) * (r ^ 2 + 1)) ≤ 2 * s * r ^ 3 :=
        mul_le_mul_of_nonneg_left hr3 (by omega : (0 : ℤ) ≤ 2 * s)
      have h3 : 2 * s * r ^ 3 < M * r ^ 2 := by
        have hr2pos : (0 : ℤ) < r ^ 2 := by
          have : 0 < r := by omega
          positivity
        have hmul := mul_lt_mul_of_pos_right h2srM hr2pos
        linarith [show (2 * s * r) * r ^ 2 = 2 * s * r ^ 3 by ring]
      linarith
    have h2Y_lt : 2 * Y < r ^ 2 :=
      lt_of_mul_lt_mul_left (by linarith : M * (2 * Y) < M * r ^ 2) (by linarith : (0 : ℤ) ≤ M)
    let w : ℤ := 2 * r - 5 * q
    have hw : 0 ≤ w := by dsimp only [w]; omega
    have hge : 4 * (2 * Y - r ^ 2) ≥
        q ^ 2 + 20 * q + 8 + (10 * q - 4) * w + w ^ 2 := by
      have hsq : 8 * s * q ≤ 8 * (3 * q - 5) * q := by nlinarith
      have hident : 4 * (2 * (r ^ 2 - r + 1 - (3 * q - 5) * q) - r ^ 2) =
          q ^ 2 + 20 * q + 8 + (10 * q - 4) * w + w ^ 2 := by
        dsimp only [w]
        ring
      dsimp only [Y]
      rw [hN3]
      linarith
    have hpos_w : 0 < q ^ 2 + 20 * q + 8 + (10 * q - 4) * w + w ^ 2 := by nlinarith
    linarith
  · by_cases h1621 : 16 * r ≤ 21 * q
    · have hqrm_pos : 0 < q + r - 1 := by omega
      have hle1 : 4 * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) ≤ s * (r - 1) * (r ^ 2 + 1) := by
        rw [← hYM]
        nlinarith
      have hle2 : 4 * (q + r - 1) * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) ≤
          (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hqrm_pos)
        have hrhs : (q + r - 1) * (s * (r - 1) * (r ^ 2 + 1)) =
            (3 * (q - 1) * (r - 1) + 1) * (r - 1) * (r ^ 2 + 1) := by
          linear_combination (r - 1) * (r ^ 2 + 1) * hsD
        linarith
      have hlt := poly_3A hqr2 h1621
      linarith
    · exact core_case3_D1_c hq5 hqr2 hqu hM5 hN3 hsD rfl hYM hY_pos h52 h1621

private lemma core_case2 {q r s M N u n D : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hqu : q = 2 * u + 1) (hs7 : 7 ≤ s) (hs_le : s ≤ 3 * q - 5)
    (hNodd : N = 2 * n + 1) (hN43 : 43 ≤ N) (hM3 : M = q ^ 2 - q + 1)
    (hnot33 : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ M ∨ r ^ 4 - r ^ 3 + r ^ 2 - r + 1 ≤ N)
    (hmain : D * M * N = s * q * M + s * r * N - s) : False := by
  have hN5 : r ^ 4 - r ^ 3 + r ^ 2 - r + 1 ≤ N := by
    rcases hnot33 with hM5' | hN5'
    · exfalso
      have hpos : 0 < q * (q ^ 2 * (q - 1)) := by
        have : 0 < q := by omega
        have : 0 < q - 1 := by omega
        positivity
      linarith [show (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) - (q ^ 2 - q + 1) =
        q * (q ^ 2 * (q - 1)) by ring]
    · exact hN5'
  let X : ℤ := D * M - s * r
  have hXN : X * N = s * (q - 1) * (q ^ 2 + 1) := by
    dsimp only [X]
    linear_combination hmain + s * q * hM3
  have hX_pos : 0 < X := by
    have hpos : 0 < s * (q - 1) * (q ^ 2 + 1) := by
      have : 0 < s := by omega
      have : 0 < q - 1 := by omega
      positivity
    nlinarith
  have hX4_mul : X * N = 4 * (s * u * (2 * u ^ 2 + 2 * u + 1)) := by
    rw [hXN, hqu]
    ring
  have hX4 : 4 ≤ X := four_le_of_mul_odd hX_pos hNodd hX4_mul
  have hle1 : 4 * (r ^ 4 - r ^ 3 + r ^ 2 - r + 1) ≤ X * N := by nlinarith
  have hle2 : s * (q - 1) * (q ^ 2 + 1) ≤ (3 * q - 5) * (q - 1) * (q ^ 2 + 1) := by
    have hpos : 0 ≤ (q - 1) * (q ^ 2 + 1) := by
      have : 0 ≤ q - 1 := by omega
      positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hs_le hpos
  have hlt := poly_case2 hq5 hqr2
  linarith

private lemma core_case3_D3 {q r s N D : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hN43 : 43 ≤ N) (hN3 : N = r ^ 2 - r + 1)
    (hD3 : 3 ≤ D) (h2DN : (2 * D - 1) * N < 2 * s * q)
    (hD_def : D = s * (q + r - 1) - 3 * (q - 1) * (r - 1)) : False := by
  have hqrm_pos : 0 < q + r - 1 := by omega
  have hlt1 : (2 * D - 1) * (q + r - 1) * N < 2 * s * q * (q + r - 1) := by
    have h := mul_lt_mul_of_pos_right h2DN hqrm_pos
    linarith [show (2 * D - 1) * (q + r - 1) * N = (2 * D - 1) * N * (q + r - 1) by ring]
  have hsD : s * (q + r - 1) = D + 3 * (q - 1) * (r - 1) := by linarith
  have hlt2 : (2 * D - 1) * (q + r - 1) * N < 2 * q * (D + 3 * (q - 1) * (r - 1)) := by
    have : 2 * s * q * (q + r - 1) = 2 * q * (D + 3 * (q - 1) * (r - 1)) := by
      linear_combination 2 * q * hsD
    linarith
  have hident : (2 * D - 1) * (q + r - 1) * N - 2 * q * (D + 3 * (q - 1) * (r - 1)) =
      2 * (D - 3) * ((q + r - 1) * N - q) +
        (5 * (q + r - 1) * N - (6 * q + 6 * q * (q - 1) * (r - 1))) := by ring
  have hterm1 : 0 ≤ 2 * (D - 3) * ((q + r - 1) * N - q) := by
    have h1 : 0 ≤ 2 * (D - 3) := by omega
    have h2 : 0 ≤ (q + r - 1) * N - q := by
      have : q ≤ (q + r - 1) * N := by
        have hqle : q ≤ q + r - 1 := by omega
        have hN1 : 1 ≤ N := by omega
        nlinarith
      omega
    exact mul_nonneg h1 h2
  have hterm2 : 0 < 5 * (q + r - 1) * N - (6 * q + 6 * q * (q - 1) * (r - 1)) := by
    rw [hN3]
    have := poly_D3 hq5 hqr2
    linarith
  linarith

private lemma core_case1 {q r s M N D : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hs_le : s ≤ 3 * q - 5) (hs7 : 7 ≤ s)
    (hD_pos : 1 ≤ D) (hM21 : 21 ≤ M) (hN43 : 43 ≤ N)
    (hN5 : r ^ 4 - r ^ 3 + r ^ 2 - r + 1 ≤ N) (h2srM : 2 * s * r < M)
    (hmain : D * M * N = s * q * M + s * r * N - s) : False := by
  have h2sqN : 2 * s * q < N := by
    have h1 : 2 * s * q ≤ 2 * (3 * q - 5) * q := by
      have hqpos : 0 ≤ 2 * q := by omega
      have h := mul_le_mul_of_nonneg_right hs_le hqpos
      linarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (poly_2sq hq5 hqr2) hN5)
  have h1 : 2 * s * r * N < M * N := mul_lt_mul_of_pos_right h2srM (by omega : (0 : ℤ) < N)
  have h2 : 2 * s * q * M < M * N := by
    have h := mul_lt_mul_of_pos_right h2sqN (by omega : (0 : ℤ) < M)
    linarith [show N * M = M * N by ring]
  have h3 : 2 * M * N ≤ 2 * D * M * N := by
    have hMN : 0 ≤ 2 * (M * N) := by positivity
    have h := mul_le_mul_of_nonneg_right hD_pos hMN
    linarith [show 1 * (2 * (M * N)) = 2 * M * N by ring,
      show D * (2 * (M * N)) = 2 * D * M * N by ring]
  linarith

private lemma core_bounds {q r s M N u v A' D : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hqu : q = 2 * u + 1) (hrv : r = 2 * v + 1)
    (hs7 : 7 ≤ s) (hs8 : s = 8 * A' - 1) (h34 : s ≠ 3 * q - 4)
    (hM_lo : q ^ 2 - q + 1 ≤ M) (hN_lo : r ^ 2 - r + 1 ≤ N)
    (hD_def : D = s * (q + r - 1) - 3 * (q - 1) * (r - 1))
    (hmain : D * M * N = s * q * M + s * r * N - s) :
    21 ≤ M ∧ 43 ≤ N ∧ 1 ≤ D ∧ (D = 1 ∨ 3 ≤ D) ∧ s ≤ 3 * q - 5 ∧
      2 * s * r < q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
  have hM21 : 21 ≤ M := by
    have : 21 ≤ q ^ 2 - q + 1 := by nlinarith
    linarith
  have hN43 : 43 ≤ N := by
    have : 43 ≤ r ^ 2 - r + 1 := by nlinarith
    linarith
  have hD_pos : 1 ≤ D := by
    have hMN : 0 < M * N := by nlinarith
    have hDMN : 0 < D * (M * N) := by
      have : D * (M * N) = D * M * N := by ring
      rw [this, hmain]
      have hsq : 0 < s * q := by nlinarith
      have hsqm : s ≤ s * q * M := by nlinarith
      have hsr : 0 < s * r := by nlinarith
      have hsrn : 0 < s * r * N := by nlinarith
      linarith
    nlinarith
  have hD_odd : D = 1 ∨ 3 ≤ D := by
    have h2 : D = 2 * (s * (u + v) - 6 * u * v + 4 * A' - 1) + 1 := by
      rw [hD_def, hqu, hrv, hs8]
      ring
    omega
  have hs_le : s ≤ 3 * q - 5 := by
    have hs_le3 : s ≤ 3 * q - 3 := by
      by_contra hgt
      have hge : 3 * q - 2 ≤ s := by omega
      have hM_gt : 3 * q - 2 < M := by nlinarith
      have h1 : s ≤ (s - 3 * q + 3) * M := by nlinarith
      have h1' : s * r * N ≤ (s - 3 * q + 3) * r * M * N := by
        have hrN : 0 < r * N := by nlinarith
        nlinarith
      have hqN : q ≤ (q - 1) * N := by nlinarith
      have h2' : s * q * M ≤ (s + 3) * (q - 1) * M * N := by
        have hM_pos : 0 < M := by linarith
        have hsq : s * q ≤ (s + 3) * ((q - 1) * N) := by nlinarith
        nlinarith
      have hdecomp : D * M * N = (s - 3 * q + 3) * r * M * N + (s + 3) * (q - 1) * M * N := by
        rw [hD_def]
        ring
      linarith
    have hs_ne3 : s ≠ 3 * q - 3 := by omega
    omega
  have hr_bound : 2 * r ≤ (3 * q - 2) * (q - 1) - 1 := by
    have hD_eq : D = (s + 3) * (q - 1) - (3 * q - 3 - s) * r := by
      rw [hD_def]
      ring
    have h1 : 2 * r ≤ (3 * q - 3 - s) * r := by nlinarith
    have h2 : (s + 3) * (q - 1) ≤ (3 * q - 2) * (q - 1) := by nlinarith
    linarith
  have h2sr_lt : 2 * s * r < q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
    have h1 : 2 * s * r ≤ (3 * q - 5) * ((3 * q - 2) * (q - 1) - 1) := by
      have hsr1 : s * (2 * r) ≤ (3 * q - 5) * ((3 * q - 2) * (q - 1) - 1) := by
        have h3q5 : 0 ≤ 3 * q - 5 := by omega
        have h2r_nn : 0 ≤ 2 * r := by omega
        exact mul_le_mul hs_le hr_bound h2r_nn h3q5
      linarith
    exact lt_of_le_of_lt h1 (poly_2sr hq5)
  exact ⟨hM21, hN43, hD_pos, hD_odd, hs_le, h2sr_lt⟩

private theorem core {q r s M N u v m n A' : ℤ}
    (hq5 : 5 ≤ q) (hqr2 : q + 2 ≤ r) (hqu : q = 2 * u + 1) (hrv : r = 2 * v + 1)
    (hs7 : 7 ≤ s) (hs8 : s = 8 * A' - 1) (h34 : s ≠ 3 * q - 4)
    (hModd : M = 2 * m + 1) (hNodd : N = 2 * n + 1)
    (hM_lo : q ^ 2 - q + 1 ≤ M) (hN_lo : r ^ 2 - r + 1 ≤ N)
    (hM_cases : M = q ^ 2 - q + 1 ∨ q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ M)
    (hN_cases : N = r ^ 2 - r + 1 ∨ r ^ 4 - r ^ 3 + r ^ 2 - r + 1 ≤ N)
    (hnot33 : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ M ∨ r ^ 4 - r ^ 3 + r ^ 2 - r + 1 ≤ N)
    (hstar : s * (q * M - 1) * (r * N - 1) = (s + 3) * (q - 1) * (r - 1) * M * N) : False := by
  let D : ℤ := s * (q + r - 1) - 3 * (q - 1) * (r - 1)
  have hmain : D * M * N = s * q * M + s * r * N - s := by
    dsimp only [D]
    linear_combination hstar
  obtain ⟨hM21, hN43, hD_pos, hD_odd, hs_le, h2sr_lt⟩ :=
    core_bounds hq5 hqr2 hqu hrv hs7 hs8 h34 hM_lo hN_lo rfl hmain
  rcases hM_cases with hM3 | hM5
  · exact core_case2 hq5 hqr2 hqu hs7 hs_le hNodd hN43 hM3 hnot33 hmain
  · rcases hN_cases with hN3 | hN5
    · -- Case 3: b ≥ 5 (L_q ≤ M) and c = 3 (N = r^2 - r + 1)
      have h2srM : 2 * s * r < M := lt_of_lt_of_le h2sr_lt hM5
      have h2DN : (2 * D - 1) * N < 2 * s * q := by
        have hmul : (2 * D - 1) * N * M < 2 * s * q * M := by
          have h1 : 2 * s * r * N < M * N := mul_lt_mul_of_pos_right h2srM (by omega : (0 : ℤ) < N)
          linarith [show (2 * D - 1) * N * M = 2 * (D * M * N) - M * N by ring]
        exact lt_of_mul_lt_mul_right hmul (by omega : (0 : ℤ) ≤ M)
      rcases hD_odd with hD1 | hD3
      · exact core_case3_D1 hq5 hqr2 hqu hrv hs7 hs_le hModd hM21 hM5 hN3 h2srM hD1 hmain
      · exact core_case3_D3 hq5 hqr2 hN43 hN3 hD3 h2DN rfl
    · -- Case 1: b ≥ 5 and c ≥ 5
      exact core_case1 hq5 hqr2 hs_le hs7 hD_pos hM21 hN43 hN5 (lt_of_lt_of_le h2sr_lt hM5) hmain

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H1 := by
  intro a b c q r hq hr hq5 hqr ha hb hc hbo hco eqn
  obtain ⟨k, rfl⟩ := hbo
  obtain ⟨l, rfl⟩ := hco
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ l := by omega
  have S0 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := a) Nat.prime_two
  have S1 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2 * k + 1) hq
  have S2 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2 * l + 1) hr
  have hqo : ∃ u : ℤ, (q : ℤ) = 2 * u + 1 := by
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨u, by omega⟩
  have hro : ∃ v : ℤ, (r : ℤ) = 2 * v + 1 := by
    obtain ⟨v, hv⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨v, by omega⟩
  have h34 : σ 1 (2 ^ a) + 4 ≠ 3 * q := by
    intro h
    have hd : 3 ∣ 2 ^ (a + 1) := ⟨q - 1, by rw [pow_succ]; omega⟩
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by norm_num)
  have hA4 : ∃ A' : ℕ, 2 ^ a = 4 * A' ∧ 1 ≤ A' := by
    refine ⟨2 ^ (a - 2), ?_, Nat.one_le_pow _ _ (by norm_num)⟩
    have hsplit : a = (a - 2) + 2 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add]
    ring
  obtain ⟨A', hA'_eq, hA'_pos⟩ := hA4
  generalize σ 1 (2 ^ a) = s at *
  generalize σ 1 (q ^ (2 * k + 1)) = S₁ at *
  generalize σ 1 (r ^ (2 * l + 1)) = S₂ at *
  have h34z : (s : ℤ) ≠ 3 * (q : ℤ) - 4 := by omega
  have hq5z : (5 : ℤ) ≤ (q : ℤ) := by omega
  have hqr_z : (q : ℤ) < (r : ℤ) := by omega
  zify at S0 S1 S2 eqn hA'_eq
  obtain ⟨u, hqu⟩ := hqo
  obtain ⟨v, hrv⟩ := hro
  have hqr2z : (q : ℤ) + 2 ≤ (r : ℤ) := by omega
  obtain ⟨mq, hmq⟩ : ∃ mq : ℤ, u * (u + 1) = 2 * mq := by
    rcases Int.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (u + 1), by linear_combination (u + 1) * ht⟩
    · exact ⟨u * (t + 1), by linear_combination u * ht⟩
  obtain ⟨mr, hmr⟩ : ∃ mr : ℤ, v * (v + 1) = 2 * mr := by
    rcases Int.even_or_odd v with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (v + 1), by linear_combination (v + 1) * ht⟩
    · exact ⟨v * (t + 1), by linear_combination v * ht⟩
  obtain ⟨M, m, w₁, hM_eq, hM_odd, hM_E⟩ := oddpow8 hqu hmq k
  obtain ⟨N, n, w₂, hN_eq, hN_odd, hN_E⟩ := oddpow8 hrv hmr l
  let E₁ : ℤ := 8 * w₁ + (k : ℤ) + 1
  let E₂ : ℤ := 8 * w₂ + (l : ℤ) + 1
  have hS1_eq : (S₁ : ℤ) = ((q : ℤ) + 1) * E₁ := by
    have hmul : ((q : ℤ) - 1) * (S₁ : ℤ) = ((q : ℤ) - 1) * (((q : ℤ) + 1) * E₁) := by
      dsimp only [E₁]
      linear_combination S1 + (q : ℤ) * hM_eq + ((q : ℤ) + 1) * hM_E
    exact mul_left_cancel₀ (by linarith : (q : ℤ) - 1 ≠ 0) hmul
  have hS2_eq : (S₂ : ℤ) = ((r : ℤ) + 1) * E₂ := by
    have hmul : ((r : ℤ) - 1) * (S₂ : ℤ) = ((r : ℤ) - 1) * (((r : ℤ) + 1) * E₂) := by
      dsimp only [E₂]
      linear_combination S2 + (r : ℤ) * hN_eq + ((r : ℤ) + 1) * hN_E
    exact mul_left_cancel₀ (by linarith : (r : ℤ) - 1 ≠ 0) hmul
  have hE_eqn : (s : ℤ) * E₁ * E₂ = 2 * (((2 : ℤ) ^ a + 1) * M * N) := by
    have hmul : (((q : ℤ) + 1) * ((r : ℤ) + 1)) * ((s : ℤ) * E₁ * E₂) =
        (((q : ℤ) + 1) * ((r : ℤ) + 1)) * (2 * (((2 : ℤ) ^ a + 1) * M * N)) := by
      linear_combination eqn - (s : ℤ) * (S₂ : ℤ) * hS1_eq -
        (s : ℤ) * (((q : ℤ) + 1) * E₁) * hS2_eq +
        2 * ((2 : ℤ) ^ a + 1) * ((r : ℤ) ^ (2 * l + 1) + 1) * hM_eq +
        2 * ((2 : ℤ) ^ a + 1) * (((q : ℤ) + 1) * M) * hN_eq
    exact mul_left_cancel₀ (mul_pos (by linarith) (by linarith)).ne' hmul
  have hs8 : (s : ℤ) = 8 * (A' : ℤ) - 1 := by linear_combination S0 + 2 * hA'_eq
  have hs7 : (7 : ℤ) ≤ (s : ℤ) := by
    have : (1 : ℤ) ≤ (A' : ℤ) := by exact_mod_cast hA'_pos
    linarith
  have hnot_kl1 : ¬ (k = 1 ∧ l = 1) := by
    rintro ⟨rfl, rfl⟩
    have h4lhs : ∃ t : ℤ, (s : ℤ) * E₁ * E₂ = 4 * t :=
      ⟨(s : ℤ) * (4 * w₁ + 1) * (4 * w₂ + 1), by dsimp only [E₁, E₂]; ring⟩
    have h4rhs : ∃ z : ℤ, 2 * (((2 : ℤ) ^ a + 1) * M * N) = 4 * z + 2 := by
      refine ⟨2 * (A' : ℤ) * (2 * m + 1) * (2 * n + 1) + 2 * m * n + m + n, ?_⟩
      rw [hA'_eq, hM_odd, hN_odd]
      ring
    obtain ⟨t, ht⟩ := h4lhs
    obtain ⟨z, hz⟩ := h4rhs
    rw [ht, hz] at hE_eqn
    omega
  have hstar : (s : ℤ) * ((q : ℤ) * M - 1) * ((r : ℤ) * N - 1) =
      ((s : ℤ) + 3) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * M * N := by
    have h2A : 2 * ((2 : ℤ) ^ a + 1) = (s : ℤ) + 3 := by linear_combination -S0
    linear_combination ((q : ℤ) - 1) * ((r : ℤ) - 1) * hE_eqn +
      (s : ℤ) * ((r : ℤ) * N - 1) * hM_E + (s : ℤ) * (((q : ℤ) - 1) * E₁) * hN_E +
      ((q : ℤ) - 1) * ((r : ℤ) - 1) * M * N * h2A
  have hM_lo : (q : ℤ) ^ 2 - (q : ℤ) + 1 ≤ M :=
    nlow (by linarith) hM_eq (show 3 ≤ 2 * k + 1 by omega) (by ring)
  have hN_lo : (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ N :=
    nlow (by linarith) hN_eq (show 3 ≤ 2 * l + 1 by omega) (by ring)
  have hM_cases : M = (q : ℤ) ^ 2 - (q : ℤ) + 1 ∨
      (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - (q : ℤ) + 1 ≤ M := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      left
      have hM3' : (q : ℤ) ^ 3 + 1 = ((q : ℤ) + 1) * M := by
        simpa only [show 2 * 1 + 1 = 3 by norm_num] using hM_eq
      have hmul : ((q : ℤ) + 1) * M = ((q : ℤ) + 1) * ((q : ℤ) ^ 2 - (q : ℤ) + 1) := by
        linear_combination -hM3'
      exact mul_left_cancel₀ (by linarith : (q : ℤ) + 1 ≠ 0) hmul
    · right
      exact nlow (by linarith) hM_eq (show 5 ≤ 2 * k + 1 by omega) (by ring)
  have hN_cases : N = (r : ℤ) ^ 2 - (r : ℤ) + 1 ∨
      (r : ℤ) ^ 4 - (r : ℤ) ^ 3 + (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ N := by
    rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · obtain rfl : l = 1 := by omega
      left
      have hN3' : (r : ℤ) ^ 3 + 1 = ((r : ℤ) + 1) * N := by
        simpa only [show 2 * 1 + 1 = 3 by norm_num] using hN_eq
      have hmul : ((r : ℤ) + 1) * N = ((r : ℤ) + 1) * ((r : ℤ) ^ 2 - (r : ℤ) + 1) := by
        linear_combination -hN3'
      exact mul_left_cancel₀ (by linarith : (r : ℤ) + 1 ≠ 0) hmul
    · right
      exact nlow (by linarith) hN_eq (show 5 ≤ 2 * l + 1 by omega) (by ring)
  have hnot33 : (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - (q : ℤ) + 1 ≤ M ∨
      (r : ℤ) ^ 4 - (r : ℤ) ^ 3 + (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ N := by
    by_cases hk2 : 2 ≤ k
    · exact Or.inl (nlow (by linarith) hM_eq (show 5 ≤ 2 * k + 1 by omega) (by ring))
    · have hl2 : 2 ≤ l := by omega
      exact Or.inr (nlow (by linarith) hN_eq (show 5 ≤ 2 * l + 1 by omega) (by ring))
  exact core hq5z hqr2z hqu hrv hs7 hs8 h34z hM_odd hN_odd hM_lo hN_lo hM_cases hN_cases
    hnot33 hstar
