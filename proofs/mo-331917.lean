import OMAStatements.S_mo_331917

/-!
Credit: @Kay0k1 for the Lean statement of this special case of MathOverflow 331917.
Source: https://mathoverflow.net/questions/331917

Take the orbit map of each vector. Evaluation at the identity recovers the vector, and the multiplication law transports the action to right translation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331917.main := by
  intro G V K _ _ _ _ ρ
  let F : V →ₗ[K] (G → V) := LinearMap.pi fun h => ρ h
  refine ⟨F, ?_, ?_⟩
  · intro x y h
    have hh : ρ 1 x = ρ 1 y := congrFun h 1
    simpa using hh
  · intro g v h
    change ρ h (ρ g v) = ρ (h*g) v
    rw [map_mul]
    rfl
