import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1
import Mathlib

-- Step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1.H1: 4n+1 centers -2+i/n on the real axis; each point of the strip is within 1/n in both coordinates.

open Set Metric


namespace OMA.P_MandR1H2R1H1

theorem cover (n : ℕ) (hn : 0 < n) :
    ∃ z : Fin (4*n+1) → ℂ,
      {x : ℂ | |x.re| ≤ 2 ∧ |x.im| ≤ 1/(n:ℝ)} ⊆ ⋃ i, closedBall (z i) (2/(n:ℝ)) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => (((-2 : ℝ) + ((i : ℕ) : ℝ) / n : ℝ) : ℂ), ?_⟩
  intro x hx
  obtain ⟨hre, him⟩ := hx
  obtain ⟨hr1, hr2⟩ := abs_le.mp hre
  set t : ℝ := (x.re + 2) * n with ht
  have t0 : 0 ≤ t := mul_nonneg (by linarith) nr.le
  have t4 : t ≤ 4 * n := by
    rw [ht]
    nlinarith
  have hj1 : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le t0
  have hj2 : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
  have hjr : ((⌊t⌋₊ : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  have hj : ⌊t⌋₊ ≤ 4 * n := by exact_mod_cast hjr
  refine mem_iUnion.mpr ⟨⟨⌊t⌋₊, by omega⟩, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have hre' : (x - (((-2 : ℝ) + ((⌊t⌋₊ : ℕ) : ℝ) / n : ℝ) : ℂ)).re =
      (t - ((⌊t⌋₊ : ℕ) : ℝ)) / n := by
    rw [Complex.sub_re, Complex.ofReal_re, ht]
    field_simp
    ring
  have him' : (x - (((-2 : ℝ) + ((⌊t⌋₊ : ℕ) : ℝ) / n : ℝ) : ℂ)).im = x.im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hb1 : |(t - ((⌊t⌋₊ : ℕ) : ℝ)) / n| ≤ 1 / n := by
    rw [abs_div, abs_of_pos nr]
    apply div_le_div_of_nonneg_right _ nr.le
    rw [abs_le]
    constructor <;> linarith
  calc ‖x - (((-2 : ℝ) + ((⌊t⌋₊ : ℕ) : ℝ) / n : ℝ) : ℂ)‖
      ≤ |(x - (((-2 : ℝ) + ((⌊t⌋₊ : ℕ) : ℝ) / n : ℝ) : ℂ)).re| +
        |(x - (((-2 : ℝ) + ((⌊t⌋₊ : ℕ) : ℝ) / n : ℝ) : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / n + 1 / n := by
        rw [hre', him']
        exact add_le_add hb1 him
    _ = 2 / n := by ring

end OMA.P_MandR1H2R1H1

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H1 :=
  OMA.P_MandR1H2R1H1.cover
