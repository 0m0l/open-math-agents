import OMAStatements.S_mo_233413
import Mathlib

open OMA.S_mo_233413 in
theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨Subtype.connectedSpace (isConnected_Icc zero_le_one), ?_⟩
  rintro ⟨mul, h⟩
  let p : FreePath := ContinuousMap.const _ ⟨0, by simp⟩
  let q : FreePath := ContinuousMap.const _ ⟨1, by simp⟩
  have h1 := (h p q ⟨1, by simp⟩).1
  have h2 := (h p q ⟨0, by simp⟩).2
  have e : leftHalf ⟨1, by simp⟩ = rightHalf ⟨0, by simp⟩ := by
    apply Subtype.ext; simp [leftHalf, rightHalf]
  rw [e, h2] at h1
  have := congrArg Subtype.val h1
  simp [p, q] at this
