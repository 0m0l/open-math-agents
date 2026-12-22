import OMAStatements.S_mo_408565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    unfold OMA.S_mo_408565.V
    rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero]
  refine ⟨hV, ?_⟩
  intro h
  apply not_differentiableAt_abs_zero
  have h2 : DifferentiableAt ℝ (fun r : ℝ => 2 * OMA.S_mo_408565.V r - r) 0 :=
    (h.const_mul 2).sub differentiableAt_id
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
  show |r| = 2 * OMA.S_mo_408565.V r - r
  rw [hV r, min_eq_left hr.2.le]
  rcases le_total 0 r with h0 | h0
  · rw [max_eq_left h0, abs_of_nonneg h0]; ring
  · rw [max_eq_right h0, abs_of_nonpos h0]; ring
