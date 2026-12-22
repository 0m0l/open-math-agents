import OMAStatements.S_mo_91720
import Mathlib
open OMA.S_mo_91720
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91720.main) := by
  intro h
  have := h (fun xy => (-xy.1^2,0)) (fun p => -p.2.1) (fun p => 1 - p.1 * p.2.1) (by fun_prop) (by fun_prop) (by fun_prop) (fun t => by fun_prop) ?_ ?_ ?_ ?_ ?_ (by simp [dy]) (by simp) 1 2 (1/2) (by norm_num) (by norm_num)
  · norm_num at this
  all_goals delta dx dy dt; simp [deriv_const_sub]
  all_goals first | fun_prop | intros; nlinarith
