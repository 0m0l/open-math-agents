import OMAStatements.S_mo_515558
import Mathlib

open OMA.S_mo_515558 in
theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  intro S V a A p
  induction p with
  | refl t => simp [reverse, first, last, Valid]
  | step l r σ c b => cases b <;> simp [reverse, first, last, Valid]
  | chain p q ihp ihq =>
    obtain ⟨hp1, hp2, hp3, hp4⟩ := ihp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := ihq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [reverse, first, last]; exact hq1
    · simp only [reverse, first, last]; exact hp2
    · simp only [reverse]; rw [hp3, hq3]
    · intro h
      simp only [reverse, Valid] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨hq4 h2, hp4 h1, by rw [hq2, hp1]; exact h3.symm⟩
