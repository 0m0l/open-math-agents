import OMAReductions.R_Erdos87_erdos_87_parts_i_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2.H1 := by
  intro h ε hε hε1
  set j : ℕ := ⌈1 / ε⌉₊ with hj
  have hq : 1 - ε ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h0 := Nat.le_ceil (1 / ε)
    rw [← hj, div_le_iff₀ hε] at h0
    nlinarith
  filter_upwards [h j] with k hk V _ G hG
  have hc : ((j : ℝ) + 1) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      ((j : ℝ) + 2) ^ k * (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
    exact_mod_cast hk V G hG
  show (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) < (SimpleGraph.diagonalGraphRamsey G : ℝ)
  calc (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)
      ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hq k) (Nat.cast_nonneg _)
    _ = ((j : ℝ) + 1) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) / ((j : ℝ) + 2) ^ k := by
        rw [div_pow]; ring
    _ < (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
