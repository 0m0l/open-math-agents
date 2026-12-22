import OMAStatements.S_mo_259475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259475.main := by
  refine ⟨fun t => t^3, fun t => t^2-1, -1, 0, by fun_prop, by fun_prop, fun y hy => ?_, by norm_num, fun y hy hn => ?_, fun a _ p i d m => ⟨fun _ => 0, fun n => n.casesOn m fun k => p * ((0:ℝ)^2-1) + i * (∑ j ∈ Finset.range (k+1), ((0:ℝ)^2-1)) + d * (((0:ℝ)^2-1) - (if k = 0 then 0 else ((0:ℝ)^2-1))), rfl, rfl, fun n => by simp, fun n => rfl, fun h => by norm_num [tendsto_nhds_unique tendsto_const_nhds h] at *⟩⟩
  · simp
    rintro rfl
    norm_num at hy
  rcases mul_eq_zero.1 (show (y-1)*(y+1) = 0 by linear_combination hy) with h | h
  · norm_num [show y = 1 by linarith]
  exact absurd (by linarith) hn
