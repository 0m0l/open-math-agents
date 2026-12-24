import OMAStatements.S_mo_288839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288839.main := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro ι d hd
  refine forall_congr' fun τ => ?_
  have h := hd τ
  generalize d τ = n at h ⊢
  interval_cases n <;> decide
