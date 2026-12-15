import OMAStatements.S_mo_501482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun a => (a, a.1 && a.2), ?_, ?_, ?_, ?_⟩
  · intro a b h
    revert a b
    decide
  · refine ⟨by funext a; rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · intro a b
      revert a b
      decide
    · intro a b
      revert a b
      decide
    · funext b
      cases b <;> rfl
  · refine ⟨by funext a; rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · intro a b
      revert a b
      decide
    · intro a b
      revert a b
      decide
    · funext b
      cases b <;> rfl
  · rintro ⟨-, l, r, hl, hr, he⟩
    have h1 : l (true, true) ≤ (true, true) := (hl (true, true) (true, true)).2 le_rfl
    have h2 : (true, true) ≤ l (true, true) := (hl (true, true) (l (true, true))).1 le_rfl
    have hlt : l (true, true) = (true, true) := le_antisymm h1 h2
    have h3 : r (true, true) ≤ ((true, true), false) :=
      (hr (true, true) ((true, true), false)).2 le_rfl
    have h4 := congrFun he (true, true)
    simp only [Function.comp_apply, id] at h4
    rw [hlt] at h4
    rw [← h4] at h3
    revert h3
    decide
