import OMAStatements.S_mo_354043

theorem OMA.solution : type_of% @OMA.S_mo_354043.main := by
  refine ⟨fun P _ KY X h => by rw [h, add_neg_cancel], fun χ d hχ ⟨c, hc⟩ => ⟨c, hc, by omega, by omega⟩,
    by decide, fun K _ h2 α p q => ⟨by simp, by ext <;> simp <;> ring, fun h => ?_, fun h => by ext <;> simp [h]⟩⟩
  have h' : -p.2 = p.2 := congrArg Prod.snd h
  exact (mul_eq_zero.mp (by linear_combination -h' : (2 : K) * p.2 = 0)).resolve_left h2
