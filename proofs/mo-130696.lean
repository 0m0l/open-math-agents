import OMAStatements.S_mo_130696

open OMA.S_mo_130696

theorem OMA.solution : type_of% @OMA.S_mo_130696.main := by
  intro t ⟨B, hB⟩
  have hconst : tensorCoeff (fun _ => 1) (fun _ => t) (fun _ => 0) (fun _ => 1) =
      (fun _ => t) := by
    funext z
    simp [tensorCoeff]
  have hsplit : tensorCoeff (fun _ => 1) id (fun z => t - z) (fun _ => 1) =
      (fun _ => t) := by
    funext z
    simp [tensorCoeff, add_comm z, sub_add_cancel]
  have hzero := hB _ _ _ _ (differentiable_const 1) (differentiable_const t)
    (differentiable_const 0) (differentiable_const 1) hconst
  have hneg := hB _ _ _ _ (differentiable_const 1) differentiable_id
    ((differentiable_const t).sub differentiable_id) (differentiable_const 1) hsplit
  rw [hconst] at hzero
  rw [show tensorCoeff (fun _ => 1) id ((fun _ => t) - id) (fun _ => 1) =
    (fun _ => t) from hsplit] at hneg
  simp [deriv_const] at hzero
  simp [deriv_id, deriv_const, hzero] at hneg
