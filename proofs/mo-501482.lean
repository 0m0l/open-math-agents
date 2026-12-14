import OMAStatements.S_mo_501482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    revert h
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
  · refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · intro a b
      obtain ⟨b1, b2⟩ := b
      cases a <;> cases b1 <;> cases b2 <;> decide
    · intro a b
      obtain ⟨⟨b1, b2⟩, b3⟩ := b
      cases a <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    · funext b
      cases b <;> rfl
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · intro a b
      obtain ⟨b1, b2⟩ := b
      cases a <;> cases b1 <;> cases b2 <;> decide
    · intro a b
      obtain ⟨⟨b1, b2⟩, b3⟩ := b
      cases a <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    · funext b
      cases b <;> rfl
  · rintro ⟨_, l, r, hl, hr, h⟩
    have hl1 : l (true, true) = (true, true) := by
      apply le_antisymm
      · exact (hl _ _).2 le_rfl
      · exact hl.le_u_l _
    have h2 := congrFun h (true, true)
    simp only [Function.comp, id, hl1] at h2
    have h3 : r (true, true) ≤ ((true, true), false) := (hr _ _).2 le_rfl
    rw [← h2] at h3
    exact absurd h3 (by decide)
