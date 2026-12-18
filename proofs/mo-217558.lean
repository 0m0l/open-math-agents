import OMAStatements.S_mo_217558
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  constructor
  · rintro ⟨hu1, hu2⟩ A c ⟨hc1, hc2⟩
    refine ⟨?_, ?_⟩
    · intro i x y
      show u i (c i _) = _
      rw [hc1, hu1]
      rfl
    · intro k i j e x
      show u j (c j _) = _
      rw [hc2, hu2]
      rfl
  · intro h
    have := h B (fun _ x => x) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    exact this
