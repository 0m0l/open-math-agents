import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1
import Mathlib
/- Adapted from drdedge's Claude Code formalization, PlaneMap.posExcess_le_six. -/
open Finset
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1.H1 := by
  intro V core defect B
  let a := fun v => if 0 < defect v then (1/2 : ℝ) else 0
  have h := B a (by intro v; unfold a; split <;> norm_num)
  have eqn : (∑ v ∈ core, a v * (defect v : ℝ)) =
      ((∑ v ∈ core, max (defect v) 0 : ℤ) : ℝ)/2 := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl ?_
    intro v _
    unfold a
    split_ifs with hv
    · rw [max_eq_left (by exact_mod_cast hv.le : (0 : ℝ) ≤ defect v)]
      ring
    · rw [max_eq_right (by exact_mod_cast le_of_not_gt hv : (defect v : ℝ) ≤ 0)]
      simp
  rw [eqn] at h
  have he : 30 * (∑ v ∈ core, max (defect v) 0) < 200 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast at h ⊢
    linarith
  omega
