import OMAStatements.S_mo_266356
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e1, ⟨i1, c1⟩, u1⟩ := h v 1
  obtain ⟨e2, ⟨i2, c2⟩, u2⟩ := h v 2
  refine ⟨e1, e2, ?_, i1, i2, fun e => ⟨fun ⟨i, c⟩ => ?_, fun r => ?_⟩⟩
  · rintro rfl; rw [c1] at c2; exact absurd c2 (by decide)
  · generalize hc : color e = k at c
    fin_cases k
    · exact absurd rfl c
    · exact Or.inl (u1 e ⟨i, hc⟩)
    · exact Or.inr (u2 e ⟨i, hc⟩)
  · rcases r with rfl | rfl
    · exact ⟨i1, by rw [c1]; decide⟩
    · exact ⟨i2, by rw [c2]; decide⟩
