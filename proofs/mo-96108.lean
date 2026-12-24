import OMAStatements.S_mo_96108

open OMA.S_mo_96108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hle, hfree⟩ := h ℕ (pure 0) Filter.pure_neBot
  have hU : U = (pure 0 : Ultrafilter ℕ) :=
    Ultrafilter.eq_of_le (by simpa only [Ultrafilter.coe_pure] using hle)
  exact hfree 0 (hU ▸ rfl)
