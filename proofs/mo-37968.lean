import OMAStatements.S_mo_37968
import Mathlib

open OMA.S_mo_37968


theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul]
  norm_num
  ring
