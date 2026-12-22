import OMAStatements.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have hd : deriv (fun x : ℝ => (x + y - 1)^2) = fun x => 2 * (x + y - 1) := by
    funext x
    simp
  refine ⟨by ring, ?_, by simp⟩
  rw [hd]
  simp
