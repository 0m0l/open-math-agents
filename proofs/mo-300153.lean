import OMAStatements.S_mo_300153

theorem OMA.solution : type_of% @OMA.S_mo_300153.main := by
  intro K V _ _ _ _ s hs T hT hsemi
  rintro ⟨P, hP⟩
  obtain ⟨a, ha⟩ := hs
  have fixed_eq_zero (w : V) (hw : T w = w) : w = 0 := by
    by_contra hw0
    have hscaled := (hP (a • w)).mp (P.smul_mem a ((hP w).mpr hw))
    rw [hsemi, hw] at hscaled
    exact ha (smul_left_injective K hw0 hscaled)
  have trace_eq_zero (w : V) : w + T w = 0 :=
    fixed_eq_zero (w + T w) (by rw [map_add, hT w, add_comm])
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hneg : T v = -v := eq_neg_of_add_eq_zero_right (trace_eq_zero v)
  have hscaled := trace_eq_zero (a • v)
  rw [hsemi, hneg, smul_neg, ← sub_eq_add_neg, ← sub_smul] at hscaled
  exact hv ((smul_eq_zero.mp hscaled).resolve_left (sub_ne_zero.mpr ha.symm))
