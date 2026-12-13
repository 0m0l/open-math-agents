import OMAStatements.S_mo_73471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73471.main := by
  rintro ⟨B, hB⟩
  obtain ⟨hpos, hroot⟩ := hB 0 (fun n => by simp)
  obtain ⟨y, hy0, hy⟩ := NormedField.exists_norm_lt (PadicComplex 2) hpos
  have hr : ∀ z, OMA.S_mo_73471.IsRoot 0 z := by
    intro z
    unfold OMA.S_mo_73471.IsRoot
    simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : PadicComplex 2)) 0)
  have := hroot y 0 (hr y) (hr 0) (by intro h; rw [h, norm_zero] at hy0; exact lt_irrefl _ hy0)
  rw [sub_zero] at this
  linarith
