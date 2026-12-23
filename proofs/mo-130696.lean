import OMAStatements.S_mo_130696
/-- The constant coefficient `t` has presentations `1·t` (value `0`) and `1·z + (t-z)·1`
(value `-1`), so no `B` exists. -/
theorem OMA.solution : type_of% @OMA.S_mo_130696.main := by
  intro t ⟨B, hB⟩
  have h1 := hB (fun _ => 1) (fun _ => t) (fun _ => 0) (fun _ => 0)
    (differentiable_const _) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (by funext z; simp [OMA.S_mo_130696.tensorCoeff])
  have h2 := hB (fun _ => 1) (fun z => z) (fun z => t - z) (fun _ => 1)
    (differentiable_const _) differentiable_id
    ((differentiable_const _).sub differentiable_id) (differentiable_const _)
    (by funext z; simp [OMA.S_mo_130696.tensorCoeff])
  have e : OMA.S_mo_130696.tensorCoeff (fun _ => 1) (fun _ => t) (fun _ => 0) (fun _ => 0) =
      OMA.S_mo_130696.tensorCoeff (fun _ => 1) (fun z => z) (fun z => t - z) (fun _ => 1) := by
    funext z; simp [OMA.S_mo_130696.tensorCoeff]
  rw [e, h2] at h1
  simp [deriv_id''] at h1
