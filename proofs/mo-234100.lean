import OMAStatements.S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  have := Fact.mk hp
  refine ⟨fun B hB => ?_, ZMod.natCast_self p, one_ne_zero⟩
  rintro ⟨a, ha1, haB, ha0⟩
  rw [ZMod.natCast_eq_zero_iff] at ha0
  have := Nat.le_of_dvd (by omega) ha0
  omega
