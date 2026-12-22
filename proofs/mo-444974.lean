import OMAStatements.S_mo_444974

open OMA.S_mo_444974

theorem OMA.solution : type_of% @OMA.S_mo_444974.main := by
  refine ⟨fun K L _ _ _ _ v ⟨x, y, hx, _, hy⟩ => ?_, fun K _ _ _ => ⟨⟨abs_nonneg, fun _ => abs_eq_zero, abs_one, abs_mul, abs_add_le⟩, fun h => ?_⟩, 2, Hyperreal.omega, ?_, ?_, fun n => ?_⟩
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v y) hx
    exact hn.not_gt (hy n)
  · have := h 1 1
    norm_num at this
  · norm_num
  · rw [Hyperreal.abs_omega]
    exact_mod_cast Hyperreal.coe_lt_omega 1
  · rw [Hyperreal.abs_omega]
    have h := Hyperreal.coe_lt_omega (2 ^ n)
    change Hyperreal.coeRingHom _ < _ at h
    rw [map_pow, map_ofNat] at h
    simpa using h
