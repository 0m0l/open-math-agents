import OMAStatements.S_mo_387097
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  dsimp
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  push_cast
  grind
