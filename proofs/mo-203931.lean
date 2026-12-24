import OMAStatements.S_mo_203931
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  refine ⟨fun p => ?_, fun w t h => ?_⟩
  · rw [p.2]
  · simp only [Prod.mk.injEq] at h
    refine ⟨⟨w.1, h.1.trans h.2.symm⟩, ⟨rfl, h.2⟩, ?_⟩
    rintro q ⟨hq, -⟩
    exact Subtype.ext hq
