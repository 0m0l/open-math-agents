import OMAStatements.S_mo_233413
import Mathlib
open OMA.S_mo_233413 in
theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨mul, h⟩
  let p : FreePath := ⟨fun _ => ⟨0, by simp⟩, continuous_const⟩
  let q : FreePath := ⟨fun _ => ⟨1, by simp⟩, continuous_const⟩
  have h1 := (h p q 1).1
  have h2 := (h p q 0).2
  have e : leftHalf 1 = rightHalf 0 := by
    apply Subtype.ext
    simp [leftHalf, rightHalf]
  rw [e, h2] at h1
  have := congrArg Subtype.val h1
  simp [p, q] at this
