import OMAStatements.S_mo_496987
import Mathlib

open OMA.S_mo_496987 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_496987.main := by
  intro K δ hK hδ
  obtain ⟨r, hr, h⟩ := exists_between (lt_min hδ (one_div_pos.2 hK))
  rw [lt_min_iff, lt_div_iff₀' hK] at h
  refine ⟨r, hr, h.1, fun x => x ^ 2 - r * x, by fun_prop, by simp, by ring, ?_⟩
  have hd : deriv (fun x => x ^ 2 - r * x) = fun x => 2 * x - r := by
    ext x; rw [deriv_fun_sub (by fun_prop) (by fun_prop)]; simp
  have hp : 0 < secondNorm r fun x => x ^ 2 - r * x := by
    simp [secondNorm, hd, hr.le, measureReal_def, hr]
  simpa using mul_lt_mul_of_pos_right h.2 hp
