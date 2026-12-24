import OMAStatements.S_mo_315620

-- Credit: @GusEllerm

theorem OMA.solution : type_of% @OMA.S_mo_315620.main := by
  intro K V W _ _ _ _ _ _ _ L s hV hW
  have hrn : Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.ker L) = 2 := by
    rw [LinearMap.finrank_range_add_finrank_ker, hV]
  have hle : Module.finrank K (LinearMap.range L) ≤ Module.finrank K W :=
    Submodule.finrank_le (LinearMap.range L)
  refine ⟨by omega, ?_⟩
  rw [← LinearMap.range_eq_top]
  constructor
  · intro hker
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · intro htop
    have hrg : Module.finrank K (LinearMap.range L) = Module.finrank K W := by
      rw [htop, finrank_top]
    omega
