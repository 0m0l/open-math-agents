import OMAStatements.S_mo_339500

open OMA.S_mo_339500

theorem OMA.solution : type_of% @OMA.S_mo_339500.main := by
  intro K inst ch t a b x h
  induction h with
  | one a b h ha hb => exact ⟨ha, hb, by rw [h, Int.cast_one]⟩
  | @glue a b c x y _ _ ih ij =>
    obtain ⟨ha, hb, rfl⟩ := ih
    obtain ⟨_, hc, rfl⟩ := ij
    refine ⟨ha, hc, ?_⟩
    field_simp
    simp only [det, w, Int.cast_sub, Int.cast_mul]
    ring
