import OMAStatements.S_mo_291061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291061.main) := by
  intro H
  obtain ⟨h, hh⟩ := H (Bool × Bool) Bool (LatticeHom.fst) (LatticeHom.snd)
  have e : h ((true, false) ⊓ (false, true)) = h (true, false) ⊓ h (false, true) := h.map_inf' _ _
  rw [hh, hh, hh] at e
  revert e
  decide
