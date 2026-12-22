import OMAStatements.S_mo_400626

-- ρ = 1 and σ the standard character ZMod 2 → circle → units; an intertwiner would force toCircle 1 = toCircle 0.
theorem OMA.solution : type_of% @OMA.S_mo_400626.main :=
  ⟨1, Circle.toUnits.comp ZMod.toCircle.toMonoidHom, by simp [Circle.norm_coe], fun ⟨f, hf⟩ =>
    (ZMod.injective_toCircle (N := 2)).ne one_ne_zero (by simpa [Circle.coe_eq_one] using hf (.ofAdd 1) 1)⟩
