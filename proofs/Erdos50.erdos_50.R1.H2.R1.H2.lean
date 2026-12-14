import OMAReductions.R_Erdos50_erdos_50_R1_H2_R1
import Mathlib

open Set

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H2_R1.H2 := by
  intro f hf x hx hxn
  rw [Metric.mem_closure_iff] at hxn
  push_neg at hxn
  obtain ⟨ε, hε, hd⟩ := hxn
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  refine ⟨min ε (min x (1 - x)), lt_min hε (lt_min hx.1 (by linarith [hx.2])), ?_⟩
  intro c hc
  have h1 := hc.1
  have h2 := hc.2
  have m1 : min ε (min x (1 - x)) ≤ ε := min_le_left _ _
  have m2 : min ε (min x (1 - x)) ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ε (min x (1 - x)) ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
  have hcI : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  rcases le_total c x with h | h
  · refine OMA.R_Erdos50_erdos_50_R1_H2_R1.density_eq_on_ratio_gap f hf hcI hxI h ?_
    ext r
    simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hr hex
    have := hd r hex
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.2] : (0:ℝ) ≤ x - r)] at this
    linarith [hr.1]
  · refine (OMA.R_Erdos50_erdos_50_R1_H2_R1.density_eq_on_ratio_gap f hf hxI hcI h ?_).symm
    ext r
    simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hr hex
    have := hd r hex
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1] : x - r ≤ 0)] at this
    linarith [hr.2]
