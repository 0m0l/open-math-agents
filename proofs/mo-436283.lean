import OMAStatements.S_mo_436283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436283.main := by
  intro D hD
  refine ⟨fun _ => 0, fun _ => Matrix.of (fun i j => if i = 1 ∧ j = 1 then (1 : ℝ) else 0),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p i j
    rfl
  · intro p i j
    simp [Matrix.of_apply, and_comm]
  · intro p h
    have h1 := congrFun (congrFun h 1) 1
    simp at h1
  · funext i
    simp [OMA.S_mo_436283.forceResultant, OMA.S_mo_436283.traction]
  · funext i
    fin_cases i <;>
      simp [OMA.S_mo_436283.momentResultant, OMA.S_mo_436283.moment, OMA.S_mo_436283.traction]
