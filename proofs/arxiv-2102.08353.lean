import OMAStatements.S_arxiv_2102_08353
import Mathlib

open OMA.S_arxiv_2102_08353

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_08353.main := by
  intro m j hm hj1 hj2 y
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj1R : (m : ℝ) + 2 ≤ j := by exact_mod_cast hj1
  have hj2R : (j : ℝ) ≤ 2 * m + 2 := by exact_mod_cast hj2
  set n := nn m j with hn
  set K := KK m with hK
  have hn0 : 0 ≤ n := by rw [hn, nn]; linarith
  have hnm : n ≤ (m : ℝ) / 2 := by rw [hn, nn]; linarith
  have hK20 : 20 ≤ K := by rw [hK, KK]; nlinarith
  have hKm : 20 * (m : ℝ) ≤ K := by rw [hK, KK]; nlinarith
  set t := y ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  set D := K + t with hD
  have hD0 : 0 < D := by linarith
  have key : Lam m j y = (-2 * n * D + 2 * n * (n - 1) * t + n * t * D) / D ^ 2 + j - 1 := by
    simp only [Lam, ← hn, ← hK, ← ht, ← hD]
    field_simp
  have hP : -D ^ 2 / 20 ≤ -2 * n * D + 2 * n * (n - 1) * t + n * t * D := by
    rcases le_or_gt (2 * m + 1) j with hj | hj
    · have hjR : (2 * m + 1 : ℝ) ≤ j := by exact_mod_cast hj
      have hn12 : n ≤ 1 / 2 := by rw [hn, nn]; linarith
      have h1 : n * (t * D - 2 * D - 2 * t) ≤ -2 * n * D + 2 * n * (n - 1) * t + n * t * D := by
        nlinarith [mul_nonneg hn0 ht0]
      have h2 : -D ^ 2 / 20 ≤ n * (t * D - 2 * D - 2 * t) := by
        rcases le_or_gt 0 (t * D - 2 * D - 2 * t) with hA | hA
        · have := mul_nonneg hn0 hA
          nlinarith
        · have h3 : (t * D - 2 * D - 2 * t) / 2 ≤ n * (t * D - 2 * D - 2 * t) := by
            nlinarith
          have h4 : -D ^ 2 / 20 ≤ (t * D - 2 * D - 2 * t) / 2 := by
            nlinarith [mul_nonneg ht0 hD0.le]
          linarith
      linarith
    · have hjR : (j : ℝ) + 1 ≤ 2 * m + 1 := by exact_mod_cast hj
      have hn1 : 1 ≤ n := by rw [hn, nn]; linarith
      have h1 : 0 ≤ 2 * n * (n - 1) * t := by
        have : 0 ≤ n - 1 := by linarith
        positivity
      have h2 : 0 ≤ n * t * D := by positivity
      have h3 : 40 * n ≤ D := by nlinarith
      nlinarith
  have hfrac : -1 / 20 ≤ (-2 * n * D + 2 * n * (n - 1) * t + n * t * D) / D ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [key]
  linarith
