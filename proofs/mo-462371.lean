import OMAStatements.S_mo_462371

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  have hrange : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ
  have hleft : ∀ S : Submodule R N, (S.comap π).map π = S := fun S => by
    rw [Submodule.map_comap_eq, hrange, top_inf_eq]
  have hright : ∀ L : {L : Submodule R M // LinearMap.ker π ≤ L},
      (⟨(L.1.map π).comap π, fun x hx => by
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
        exact Submodule.zero_mem _⟩ : {L : Submodule R M // LinearMap.ker π ≤ L}) = L := by
    intro L
    apply Subtype.ext
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hker : x - y ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
      have hx : x = y + (x - y) := (add_sub_cancel y x).symm
      rw [hx]
      exact L.1.add_mem hy (L.2 hker)
    · intro hx
      exact ⟨x, hx, rfl⟩
  let e : Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L} :=
    { toFun := fun S => ⟨S.comap π, fun x hx => by
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
        exact S.zero_mem⟩
      invFun := fun L => L.1.map π
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro S₁ S₂
        constructor
        · intro h
          rw [← hleft S₁, ← hleft S₂]
          exact Submodule.map_mono h
        · intro h
          exact Submodule.comap_mono h }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩
