import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R2.H1 := by
  intro hK
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := hK (Nat.ceil b)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : N ≤ n := (le_max_left N 1).trans hn
  have h1n : 1 ≤ n := (le_max_right N 1).trans hn
  have hmul := hN n hNn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr h1n
  refine (Nat.le_ceil b).trans ?_
  rw [le_div_iff₀ hpos]
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr hmul
