import OMAStatements.S_mo_41358

-- Range = kernel by simp to an integer divisibility statement closed by omega; index via surjectivity.
open OMA.S_mo_41358

theorem OMA.solution : type_of% @OMA.S_mo_41358.main := by
  rw [show sumLattice.range = parityMap.ker by
    ext ⟨a, b⟩
    simp [sumLattice, parityMap, -Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨by omega, fun ⟨c, _⟩ => ⟨c, a - c, by omega⟩⟩, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.2 fun z => ⟨(z.val, 0), by simp [parityMap]⟩]
  simp
