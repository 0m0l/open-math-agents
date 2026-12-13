import OMAStatements.S_mo_208039
import Mathlib

open OMA.S_mo_208039 in
theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hx hy ht
  have key : step dx dy dt (step dx dy dt origin) (-1) 1 = -(dy * dt / (2 * dx)) := by
    simp [step, origin]
    ring
  refine ⟨key, ?_⟩
  rintro ⟨p, h0, hs, hn⟩
  have h2 : p 2 = step dx dy dt (step dx dy dt origin) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hs 1, show (1 : ℕ) = 0 + 1 from rfl, hs 0, h0]
  have h3 := hn 2 (-1) 1
  rw [h2, key] at h3
  have : 0 < dy * dt / (2 * dx) := by positivity
  linarith
