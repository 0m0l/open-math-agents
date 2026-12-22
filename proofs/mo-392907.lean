import OMAStatements.S_mo_392907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hLip x h hne
  have h1 := hLip (x - h) x
  have h2 := hLip (x + h) x
  rw [show x - h - x = -h by ring, abs_neg] at h1
  rw [show x + h - x = h by ring] at h2
  apply (div_le_iff₀ (abs_pos.mpr hne)).2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith
