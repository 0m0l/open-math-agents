import OMAStatements.S_mo_445379
import Mathlib

open OMA.S_mo_445379 in
theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  intro l h
  have key : ∀ l : List Patch, period ⟨0,1,0,0,-1,0⟩ l = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [period, ih, add_zero]
      have e : (fun p => value ⟨0,1,0,0,-1,0⟩ (c.u p) (c.v p)) = fun _ => 0 := by
        funext p
        rw [c.cr p]
        simp only [value]
        ring
      rw [e, c.zero]
  have h1 := h ⟨0,1,0,0,-1,0⟩
  rw [key l] at h1
  simp [cup, alpha] at h1
