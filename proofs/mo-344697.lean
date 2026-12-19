import OMAStatements.S_mo_344697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344697.main := by
  intro n k hn hk
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) k (fun _ _ => zero_le_one)
    (by simpa using hn) (fun i _ => hk i)
  simpa using h
