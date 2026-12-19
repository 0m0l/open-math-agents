import OMAStatements.S_mo_384994

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  have hfx : IsGenericPoint (f x) (closure (f '' Z)) := hx.image f.continuous
  constructor
  · rintro ⟨W, hW, hcl⟩
    exact ⟨x, W, hx, hW, hcl ▸ hfx⟩
  · rintro ⟨y, W, hy, hW, hyW⟩
    have hxy : x = y := hx.eq hy
    subst hxy
    refine ⟨W, hW, ?_⟩
    rw [← hfx.def, ← hyW.def]
