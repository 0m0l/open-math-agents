import OMAStatements.S_mo_416771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416771.main := by
  intro α _ _ a b ha hab
  refine ⟨fun x => x ⊔ a, ?_, fun x => rfl, ?_, ?_, ⟨⊥, b, ?_⟩, ⟨⊥, ?_⟩⟩
  · intro d hd _ s hs
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact sup_le_sup_right (hs.1 hx) a
    · intro u hu
      obtain ⟨x0, hx0⟩ := hd
      have h1 : s ≤ u := hs.2 (fun x hx => le_trans le_sup_left (hu ⟨x, hx, rfl⟩))
      have h2 : a ≤ u := le_trans le_sup_right (hu ⟨x0, hx0, rfl⟩)
      exact sup_le h1 h2
  · simpa using ha.ne'
  · simpa using hab.le
  · simp only [bot_sup_eq, sup_of_le_left hab.le]
    exact hab.ne
  · simpa using ha.ne'
