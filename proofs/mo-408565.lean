import OMAStatements.S_mo_408565
import Mathlib
open OMA.S_mo_408565

-- Problem: When do volumes depend real-analytically on the parameters defining the regions?
-- Upstream: formal-conjectures statements/mo-408565.lean:0 (declaration OMA.S_mo_408565.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, V r = max (min r 1) 0 := by
    intro r
    have hs : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    unfold V
    rw [hs, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero]
  refine ⟨hV, fun hd => not_differentiableAt_abs_zero ?_⟩
  have hg : DifferentiableAt ℝ (fun r => 2 * V r - r) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  apply hg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr
  rw [hV, min_eq_left (le_of_lt hr)]
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

