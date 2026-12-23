import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1
import Mathlib

/-!
Step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1.H1: covering a thin strip.

Take the centres `z i = -2 + i / n` (`0 ≤ i ≤ 4n`) on the real axis. For `x` with `|Re x| ≤ 2` and
`|Im x| ≤ 1/n`, let `k = ⌊(Re x + 2) n⌋ ≤ 4n`. Then `|Re x - z k| ≤ 1/n` and `|Im x| ≤ 1/n`, so
`dist x (z k) ≤ |Re (x - z k)| + |Im (x - z k)| ≤ 2/n`.
-/

open Set Metric in
theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H1 := by
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ((-2 + (i : ℝ) / n : ℝ) : ℂ), ?_⟩
  intro x hx
  obtain ⟨hre, him⟩ := hx
  rw [abs_le] at hre
  have ht0 : 0 ≤ (x.re + 2) * n := by
    apply mul_nonneg _ hnR.le
    linarith [hre.1]
  have ht4 : (x.re + 2) * n ≤ 4 * n := by
    nlinarith [hre.2]
  set k := ⌊(x.re + 2) * n⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (x.re + 2) * n := Nat.floor_le ht0
  have hk2 : (x.re + 2) * n < k + 1 := Nat.lt_floor_add_one _
  have hk4 : k < 4 * n + 1 := by
    have : (k : ℝ) < 4 * n + 1 := by linarith
    exact_mod_cast this
  refine mem_iUnion.mpr ⟨⟨k, hk4⟩, ?_⟩
  rw [mem_closedBall, Complex.dist_eq]
  have hre' : |(x - ((-2 + ((k : ℕ) : ℝ) / n : ℝ) : ℂ)).re| ≤ 1 / n := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_le]
    have e1 : x.re - (-2 + (k : ℝ) / n) = ((x.re + 2) * n - k) / n := by
      field_simp
      ring
    rw [e1]
    constructor
    · rw [le_div_iff₀ hnR]
      have : (-(1 / (n : ℝ))) * n = -1 := by field_simp
      linarith
    · rw [div_le_div_iff_of_pos_right hnR]
      linarith
  have him' : |(x - ((-2 + ((k : ℕ) : ℝ) / n : ℝ) : ℂ)).im| ≤ 1 / n := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact him
  calc ‖x - ((-2 + ((k : ℕ) : ℝ) / n : ℝ) : ℂ)‖
      ≤ |(x - ((-2 + ((k : ℕ) : ℝ) / n : ℝ) : ℂ)).re| +
        |(x - ((-2 + ((k : ℕ) : ℝ) / n : ℝ) : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / n + 1 / n := add_le_add hre' him'
    _ = 2 / n := by ring
