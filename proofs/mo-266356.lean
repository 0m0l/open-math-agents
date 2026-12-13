import OMAStatements.S_mo_266356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e1, ⟨hi1, hc1⟩, hu1⟩ := h v 1
  obtain ⟨e2, ⟨hi2, hc2⟩, hu2⟩ := h v 2
  refine ⟨e1, e2, ?_, hi1, hi2, fun e => ⟨?_, ?_⟩⟩
  · rintro rfl
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  · rintro ⟨hi, hne⟩
    have hcol : color e = 1 ∨ color e = 2 := by
      revert hne
      generalize color e = c
      fin_cases c <;> simp
    rcases hcol with hc | hc
    · exact Or.inl (hu1 e ⟨hi, hc⟩)
    · exact Or.inr (hu2 e ⟨hi, hc⟩)
  · rintro (rfl | rfl)
    · exact ⟨hi1, by rw [hc1]; decide⟩
    · exact ⟨hi2, by rw [hc2]; decide⟩
