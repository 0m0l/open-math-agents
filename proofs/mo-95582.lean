import OMAStatements.S_mo_95582

theorem OMA.solution : type_of% @OMA.S_mo_95582.main := by
  intro K V _ _ _ F m x y z a b c d hx hy hz he hd hne
  rw [hx, hy, hz] at he
  simp only [map_smul, LinearMap.smul_apply, smul_smul] at he
  have h2 : (d - a * (b * c)) • m x y z = 0 := by
    rw [sub_smul, ← hd, he]
    ring_nf
    simp
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
