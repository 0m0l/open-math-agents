import OMAReductions.R_erdos_301_R2
import Mathlib

open Filter in
open scoped Topology in
theorem OMA.solution : OMA.R_erdos_301_R2.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h (m + 1) (by omega)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, hlo, hhi⟩ := hN₀ N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast h1
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hme : 1 < ε * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hm1] at hm; linarith
  have lo : ((m + 1 : ℕ) : ℝ) * N ≤ 2 * ((m + 1 : ℕ) : ℝ) * (OMA.S_erdos_301.f N : ℝ) + N := by
    exact_mod_cast hlo
  have hi : 2 * ((m + 1 : ℕ) : ℝ) * (OMA.S_erdos_301.f N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * N + N := by
    exact_mod_cast hhi
  push_cast at lo hi
  rw [Real.dist_eq, abs_sub_lt_iff]
  set F : ℝ := (OMA.S_erdos_301.f N : ℝ)
  have hF : 0 ≤ F := by positivity
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn]
    nlinarith [mul_lt_mul_of_pos_right hme hn]
  · rw [sub_lt_comm, lt_div_iff₀ hn]
    nlinarith [mul_lt_mul_of_pos_right hme hn]
