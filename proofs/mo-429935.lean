import OMAStatements.S_mo_429935
open OMA.S_mo_429935

-- Destructure u, unfold, read the three coordinates off h at basis vectors; part 4 is a coprod of scalings.
theorem OMA.solution : type_of% @OMA.S_mo_429935.main := by
  refine ⟨fun ⟨a,b,c⟩ => ?_, fun ⟨a,b,c⟩ => ?_, fun k w hk => by
    rw [show ((-1,1,0):Cartan) = (0,1,0) - (1,0,0) by simp, map_sub, hk]
    exact ⟨rfl, fun ⟨⟨n,hn⟩,j,hj⟩ => ⟨⟨j, by rw [hj, sub_eq_iff_eq_add] at hn; norm_cast at hn; omega⟩, hj⟩, fun ⟨j,hj⟩ => ⟨⟨k-j, by rw [hj, Nat.cast_sub j.is_le]⟩, j, hj⟩⟩,
    fun k j q => ⟨.coprod (j.1•.id) (.coprod (k•.id) (q•.id)), by simp⟩⟩ <;>
  simp [represents, form, delta, alpha] <;>
  exact ⟨fun h => ⟨by linear_combination h 1 0 0/2, by simpa using h 0 0 1, by simpa using h 0 1 0⟩, by rintro ⟨rfl,rfl,rfl⟩ x y z; ring⟩
