import OMAStatements.S_mo_328739
import Mathlib
open OMA.S_mo_328739

-- With four equal weights, the prior norm at 1/2 is 1/2, but the first visit weighs 1/4.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328739.main) := fun h =>
  absurd ((h 1 4 0 (fun _ => 1/4) one_pos (by decide) (by norm_num)
    (by norm_num)).1 (1/2) (by norm_num) (by norm_num))
  (by norm_num [weightedVisits, visits, priorNorm, ← Real.sqrt_eq_rpow])
