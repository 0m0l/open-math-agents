import OMAStatements.S_mo_320124

-- n = 3 = 1^3+1^3+1^3; the facts x <= x^3 for a, b, c let omega pin a = b = c = 1.
theorem OMA.solution : type_of% @OMA.S_mo_320124.main :=
  ⟨3, by omega, Set.ncard_eq_one.2 ⟨(1,1,1), Set.eq_singleton_iff_unique_mem.2 ⟨⟨one_pos, le_rfl, le_rfl, rfl⟩, fun ⟨a,b,c⟩ ⟨h,i,j,k⟩ => by
    have h3 := @Nat.le_self_pow 3 (by decide)
    have := h3 a; have := h3 b; have := h3 c
    simp at *; omega⟩⟩⟩
