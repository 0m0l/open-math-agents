import OMAStatements.S_mo_445379
import Mathlib

namespace OMA.MO445379

open OMA.S_mo_445379

open OMA.S_mo_445379

theorem main' : 
    ∀ l : List Patch, ¬ ∀ b : Form, cup alpha b = period b l
    := by
  intro l h
  have hz : ∀ m : List OMA.S_mo_445379.Patch, OMA.S_mo_445379.period ⟨0, 1, 0, 0, -1, 0⟩ m = 0 := by
    intro m
    induction m with
    | nil => rfl
    | cons c t ih =>
      have e : (fun p => OMA.S_mo_445379.value ⟨0, 1, 0, 0, -1, 0⟩ (c.u p) (c.v p)) = fun _ => (0 : ℝ) := by
        funext p
        rw [c.cr p]
        simp only [OMA.S_mo_445379.value]
        ring
      show c.integral (fun p => OMA.S_mo_445379.value ⟨0, 1, 0, 0, -1, 0⟩ (c.u p) (c.v p)) + OMA.S_mo_445379.period ⟨0, 1, 0, 0, -1, 0⟩ t = 0
      rw [e, c.zero, ih, add_zero]
  have h1 := h ⟨0, 1, 0, 0, -1, 0⟩
  rw [hz l] at h1
  norm_num [OMA.S_mo_445379.cup, OMA.S_mo_445379.alpha] at h1

end OMA.MO445379

theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  exact OMA.MO445379.main'
