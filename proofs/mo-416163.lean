import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    have h : g.det ^ 2 * hyper a = hyper a := by rw [hg]; simp
    refine ⟨?_, ?_, ?_⟩ <;> apply Eq.trans _ h <;>
      simp only [hyper, act1, act2, act3, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    norm_num [hyper]
